import Target
import Mathlib.Tactic

open scoped BigOperators

namespace ParitySymmetry

def flipBit : Equiv.Perm (Fin 2) where
  toFun j := 1 - j
  invFun j := 1 - j
  left_inv := by decide
  right_inv := by decide

def flipBob : Equiv.Perm ActiveModes := Equiv.prodCongr (Equiv.refl _) flipBit
def flipCut : Equiv.Perm ActiveCut := Equiv.prodCongr (Equiv.refl _) flipBob

def flipBranch (z : SectorBranch) : SectorBranch := fun a b => z a (flipBob b)

def flipState (A : Matrix ActiveCut ActiveCut ℂ) : Matrix ActiveCut ActiveCut ℂ :=
  A.submatrix flipCut flipCut

private theorem flip_mul (A B : Matrix ActiveCut ActiveCut ℂ) :
    flipState (A * B) = flipState A * flipState B :=
  (Matrix.submatrix_mul_equiv A B flipCut flipCut flipCut).symm

private theorem flip_add (A B : Matrix ActiveCut ActiveCut ℂ) :
    flipState (A + B) = flipState A + flipState B := rfl

private theorem flip_smul (s : ℂ) (A : Matrix ActiveCut ActiveCut ℂ) :
    flipState (s • A) = s • flipState A := rfl

private theorem flip_one : flipState 1 = 1 := Matrix.submatrix_one_equiv _

private theorem flip_x (i j : Fin 2) : pauliX (flipBit i) (flipBit j) = pauliX i j := by
  simp [pauliX]

private theorem flip_one_bit (i j : Fin 2) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) (flipBit i) (flipBit j) = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  simp [Matrix.one_apply]

private theorem flip_q1 : flipState activeQOne = activeQOne := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change activeTensor (-pauliY) pauliZ a c *
      (pauliX b.1 d.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) (flipBit b.2) (flipBit d.2)) = _
  rw [flip_one_bit]
  rfl

private theorem flip_q2 : flipState activeQTwo = activeQTwo := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change activeTensor pauliX pauliZ a c *
      (pauliY b.1 d.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) (flipBit b.2) (flipBit d.2)) = _
  rw [flip_one_bit]
  rfl

private theorem flip_q3 : flipState activeQThree = activeQThree := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change activeTensor 1 (-pauliY) a c * (pauliZ b.1 d.1 * pauliX (flipBit b.2) (flipBit d.2)) = _
  rw [flip_x]
  rfl

private theorem flip_parity : ∀ b, occupationParity (flipBob b) = !occupationParity b := by
  decide

private theorem flip_total_parity (a b : ActiveModes) (even : Bool) :
    ((occupationParity a == occupationParity (flipBob b)) = even) ↔
      ((occupationParity a == occupationParity b) = !even) := by
  rw [flip_parity]
  cases occupationParity a <;> cases occupationParity b <;> cases even <;> decide

private theorem flip_projector (even : Bool) : flipState (activeProjector even) =
    activeProjector (!even) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  have hEq : flipCut (a,b) = flipCut (c,d) ↔ (a,b) = (c,d) := flipCut.injective.eq_iff
  change (if flipCut (a,b) = flipCut (c,d) ∧
    (occupationParity a == occupationParity (flipBob b)) = even then (1 : ℂ) else 0) = _
  simp only [hEq, flip_total_parity, activeProjector]

theorem state_transport (s : ℝ) (even : Bool) :
    flipState (activeSectorState s even) = activeSectorState s (!even) := by
  simp only [activeSectorState, flip_smul, flip_mul, flip_projector, flip_add, flip_one,
    flip_q1, flip_q2, flip_q3]

theorem parity_transport {even : Bool} {z : SectorBranch} (h : branchParity even z) :
    branchParity (!even) (flipBranch z) := by
  intro a b hab
  exact h a (flipBob b) (mt (flip_total_parity a b even).1 hab)

private theorem flip_occupation : ∀ (even : Bool) (i : Fin 2),
    flipBob (occupationIndex even i) = occupationIndex (!even) i := by
  decide

private theorem flip_block (z : SectorBranch) (a b : Bool) :
    branchBlock (flipBranch z) a b = branchBlock z a (!b) := by
  ext i j
  exact congrArg (z (occupationIndex a i)) (flip_occupation b j)

theorem gaussian_transport {even : Bool} {z : SectorBranch} (h : branchGaussian even z) :
    branchGaussian (!even) (flipBranch z) := by
  simpa only [branchGaussian, flip_block, Bool.not_not] using h

theorem gram_transport (z : SectorBranch) :
    flipBranch z * (flipBranch z).conjTranspose = z * z.conjTranspose := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flipBranch]
  exact Equiv.sum_comp flipBob (fun k => z a k * star (z b k))

theorem cost_transport (z : SectorBranch) : branchCost (flipBranch z) = branchCost z := by
  have transport (A B : Matrix ActiveModes ActiveModes ℂ)
      (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) : hA.eigenvalues = hB.eigenvalues := by
    subst B
    rfl
  unfold branchCost
  rw [transport _ _ _ _ (gram_transport z)]

theorem ensemble_transport {s x : ℝ} {even gaussian : Bool}
    (h : x ∈ activeEnsembleCosts s even gaussian) : x ∈ activeEnsembleCosts s (!even) gaussian := by
  obtain ⟨n, weight, z, nonnegative, sum, unit, parity, gauss, density, cost⟩ := h
  refine ⟨n, weight, fun j => flipBranch (z j), nonnegative, sum, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    calc
      _ = ∑ a, ∑ b, Complex.normSq (z j a b) := by
        apply Finset.sum_congr rfl
        intro a _
        exact Equiv.sum_comp flipBob (fun b => Complex.normSq (z j a b))
      _ = 1 := unit j
  · exact fun j => parity_transport (parity j)
  · exact fun hg j => gaussian_transport (gauss hg j)
  · intro a b
    have hState := congrArg (fun (M : Matrix ActiveCut ActiveCut ℂ) => M a b) (state_transport s even)
    exact (density (flipCut a) (flipCut b)).trans hState
  · simpa only [cost_transport] using cost

theorem formation_sector_symmetry (s : ℝ) (gaussian : Bool) :
    activeFormation s true gaussian = activeFormation s false gaussian := by
  unfold activeFormation
  congr 1
  ext x
  exact ⟨fun h => ensemble_transport h, fun h => ensemble_transport h⟩

theorem parity_gap (s : ℝ) : formationParityGapAgrees s := by
  unfold formationParityGapAgrees
  rw [formation_sector_symmetry s true, formation_sector_symmetry s false]

end ParitySymmetry
