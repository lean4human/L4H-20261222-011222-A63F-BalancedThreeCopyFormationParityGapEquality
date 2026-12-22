import Target
import ParitySymmetry

theorem wishpool_solution : wishpool_target_prop :=
  ⟨ParitySymmetry.parity_gap _, ParitySymmetry.parity_gap _, ParitySymmetry.parity_gap _⟩
