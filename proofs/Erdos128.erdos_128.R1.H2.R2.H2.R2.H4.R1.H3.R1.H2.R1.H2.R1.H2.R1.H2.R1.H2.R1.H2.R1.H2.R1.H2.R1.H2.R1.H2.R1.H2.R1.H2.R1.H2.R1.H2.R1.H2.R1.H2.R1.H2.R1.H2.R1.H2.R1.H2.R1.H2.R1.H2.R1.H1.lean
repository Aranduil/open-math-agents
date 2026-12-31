import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy for the first proof in #412337.
-- Credit: @sashaMSU
open Finset OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ M n e d D J _ small bounds
  let N := fun x => univ.filter (G.Adj x)
  let H := fun x => ∑ y ∈ N x, d y
  have card (x) : (N x).card = d x := (ncard_neighborSet_eq_card_filter G x).symm
  have deg : ∑ x, d x = 2*e := (two_mul_edgeSet_ncard G).symm
  have cover (x) : e ≤ (G.induce (Set.univ \ G.neighborSet x)).edgeSet.ncard + H x := by
    let S := (N x)ᶜ
    have eq : Set.univ \ G.neighborSet x = (S : Set V) := by
      ext y
      simp [S,N]
    rw [eq]
    have split (u) : d u = (S.filter (G.Adj u)).card + ((N x).filter (G.Adj u)).card := by
      rw [← card, ← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
        (show Disjoint S (N x) by exact disjoint_compl_left)), ← filter_union]
      rw [show S ∪ N x = univ by ext; simp [S]; tauto]
    have cross : ∑ u ∈ S, ((N x).filter (G.Adj u)).card ≤ H x := by
      have boole (u) : ((N x).filter (G.Adj u)).card = ∑ y ∈ N x, if G.Adj u y then 1 else 0 := by
        rw [← sum_filter]; simp
      simp only [boole]
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← card]
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.symm⟩
    have hs : ∑ u ∈ S, d u = 2*(G.induce (S : Set V)).edgeSet.ncard +
        ∑ u ∈ S, ((N x).filter (G.Adj u)).card := by
      rw [two_mul_induce_edgeSet_ncard, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => split u
    have ht : H x + ∑ u ∈ S, d u = 2*e := (sum_add_sum_compl (N x) d).trans deg
    omega
  have pt (x) :
      4*e*d x + 3*n*d x^2 + (n+1)*d x ≤
        (n^2)*d x + 2*d x^2 + 2*d x^3 + 4*(d x*H x) := by
    have hx := small x
    have hl : 2*d x < n := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h, mul_zero] at hx
      omega
    have hg : 4*e+1 ≤ 4*H x+(n-1-d x)*(n-2*d x) := by have := cover x; omega
    zify [show 1 ≤ n by omega, show d x ≤ n-1 by omega, hl.le] at hg ⊢
    linear_combination (d x : ℤ) * hg
  have total := sum_le_sum (s := univ) (fun x _ => pt x)
  simp only [sum_add_distrib, ← mul_sum, deg] at total
  have flip (f : V → ℕ) : (∑ x, ∑ y ∈ N x, f y) = ∑ y, d y * f y := by
    unfold N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp_rw [show ∀ x, G.Adj x y ↔ G.Adj y x from fun x => G.adj_comm x y]
    rw [← sum_filter, sum_const, smul_eq_mul, ← card]
  have cap (x) : d x^2 + H x ≤ d x*M := by
    have h := sum_le_sum (s := N x) fun y hy => (bounds x y (mem_filter.mp hy).2).2
    simpa only [sum_add_distrib, sum_const, smul_eq_mul, card, pow_two] using h
  have de : D ≤ M*e := by
    have h := sum_le_sum (s := univ) (fun x _ => cap x)
    rw [sum_add_distrib, ← sum_mul, deg] at h
    have eq : (∑ x, H x) = D := by simpa [D,pow_two] using flip d
    unfold D at *
    linarith
  let k := n/2
  have gain (x) : d x^3 + 2*(d x*H x) + (∑ y ∈ N x, d y^2) + k*M*d x ≤
      (M+k)*(d x^2+H x) := by
    have h := sum_le_sum (s := N x) (f := fun y => d x^2 + 2*d x*d y + d y^2 + k*M)
      (g := fun y => (M+k)*(d x + d y)) (by
        intro y hy
        obtain ⟨hl,hu⟩ := bounds x y (mem_filter.mp hy).2
        change k ≤ _ at hl
        nlinarith)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, card, ← mul_sum] at h
    unfold H
    linarith
  have h := sum_le_sum (s := univ) (fun x _ => gain x)
  simp only [sum_add_distrib, ← mul_sum, deg, H, flip] at h
  simp only [← pow_succ', ← pow_two, Nat.reduceAdd] at h
  unfold H at total
  unfold D J at *
  change 8*e^2+3*n*_+2*_+2*(n+1)*e+4*k*(M*e-_) ≤ _ 
  have hk := congrArg (fun a => k*a) (Nat.sub_add_cancel de)
  linarith only [h, total, hk]
