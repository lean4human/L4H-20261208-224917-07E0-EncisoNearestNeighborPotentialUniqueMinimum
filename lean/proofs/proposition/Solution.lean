-- trureturing-ref: e1232e1d7d19b06c360ba2a2ced25cdf56be908e
import Target
import D5.S3.Quantum.SpinChains.NearestNeighborFreezingUniqueMinimum

/-- In the two-site cycle both neighbors of each site are the other site. -/
private theorem two_site_minimum :
    ∃ ξ : Fin 2 → ℝ, StrictMono ξ ∧ EncisoFreezing.Sites ξ ∧
      ∀ x : Fin 2 → ℝ, StrictMono x →
        EncisoFreezing.U ξ ≤ EncisoFreezing.U x ∧
        (EncisoFreezing.U x = EncisoFreezing.U ξ → x = ξ) := by
  let ξ : Fin 2 → ℝ := fun i => if i = 0 then -1 else 1
  have hrot0 : finRotate 2 0 = 1 := by decide
  have hrot1 : finRotate 2 1 = 0 := by decide
  have hprev0 : (finRotate 2).symm 0 = 1 := by decide
  have hprev1 : (finRotate 2).symm 1 = 0 := by decide
  have hmono : StrictMono ξ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    norm_num [ξ]
  have hsites : EncisoFreezing.Sites ξ := by
    intro i
    fin_cases i <;> norm_num [ξ, hrot0, hrot1, hprev0, hprev1]
  have hvalue : EncisoFreezing.U ξ = 4 := by
    norm_num [EncisoFreezing.U, Fin.sum_univ_two, ξ, hrot0, hrot1, hprev0, hprev1]
  refine ⟨ξ, hmono, hsites, ?_⟩
  intro x hx
  let d := x 1 - x 0
  have hd : 0 < d := sub_pos.mpr (hx (by decide : (0 : Fin 2) < 1))
  have hback : x 0 - x 1 = -d := by dsimp [d]; ring
  have hforward : x 1 - x 0 = d := rfl
  have hsquare :
      EncisoFreezing.U x =
        4 + (x 0 + x 1) ^ 2 / 2 + (d - 4 / d) ^ 2 / 2 := by
    simp only [EncisoFreezing.U, Fin.sum_univ_two, hrot0, hrot1, hprev0, hprev1,
      hback, hforward]
    field_simp [ne_of_gt hd]
    dsimp only [d]
    ring
  rw [hvalue]
  constructor
  · linarith [sq_nonneg (x 0 + x 1), sq_nonneg (d - 4 / d)]
  · intro heq
    have hsum : x 0 + x 1 = 0 := by
      have h : (x 0 + x 1) ^ 2 = 0 := by nlinarith only [hsquare, heq, sq_nonneg (d - 4 / d)]
      exact sq_eq_zero_iff.mp h
    have hgap : d - 4 / d = 0 := by
      have h : (d - 4 / d) ^ 2 = 0 := by nlinarith only [hsquare, heq, sq_nonneg (x 0 + x 1)]
      exact sq_eq_zero_iff.mp h
    have hd2 : d = 2 := by
      have hproduct := (eq_div_iff (ne_of_gt hd)).mp (sub_eq_zero.mp hgap)
      nlinarith only [hproduct, hd]
    have hzero : x 0 = -1 := by dsimp [d] at hd2; linarith
    have hone : x 1 = 1 := by linarith
    funext i
    fin_cases i <;> norm_num [ξ, hzero, hone]

theorem wishpool_solution : wishpool_target_prop := by
  intro N hN
  by_cases h : N = 2
  · subst N
    exact two_site_minimum
  · exact D5.S3.Quantum.SpinChains.NearestNeighborFreezingUniqueMinimum.result N (by omega)
