import OMAReductions.R_opg_partitioning_edge_connectivity_R2_H2_R1

-- Credit: @GusEllerm

namespace OMA.P_opg_partitioning_edge_connectivity_R2_H2_R1_H1

open OMA.S_opg_partitioning_edge_connectivity
open OMA.R_opg_partitioning_edge_connectivity_R2_H2_R1
open Finset

private def shift {N : ℕ} (hN : 0 < N) (c : ℕ) (i : Fin N) : Fin N :=
  ⟨(i.val + c) % N, Nat.mod_lt _ hN⟩

private def cdiff (N : ℕ) (z : Fin N × Fin N) : ℕ :=
  (z.2.val + N - z.1.val) % N

private lemma shift_add {N : ℕ} (hN : 0 < N) (c d : ℕ) (i : Fin N) :
    shift hN (c + d) i = shift hN d (shift hN c i) := by
  ext
  simp only [shift, Nat.mod_add_mod, Nat.add_assoc]

private lemma shift_zero {N : ℕ} (hN : 0 < N) (i : Fin N) :
    shift hN 0 i = i := by
  ext
  simp only [shift, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

private lemma add_mod_cancel {N a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (h : (a + c) % N = (b + c) % N) : a = b := by
  have hm : ∀ x, x < N → (x + c) % N = if x + c < N then x + c else x + c - N := by
    intro x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : x + c - N < N := by omega
      have hadd : x + c = (x + c - N) + N := by omega
      conv_lhs => rw [hadd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
  rw [hm a ha, hm b hb] at h
  split_ifs at h <;> omega

private lemma shift_injective {N : ℕ} (hN : 0 < N) (c : ℕ) :
    Function.Injective (shift hN c) := by
  intro i j hij
  have hval : (i.val + c) % N = (j.val + c) % N := congrArg Fin.val hij
  have h1 : (i.val + c % N) % N = (j.val + c % N) % N := by
    simpa [Nat.add_mod] using hval
  ext
  exact add_mod_cancel i.isLt j.isLt (Nat.mod_lt c hN) h1

private lemma shift_ne_of_lt {N : ℕ} (hN : 0 < N) (off r₁ r₂ : ℕ) (i : Fin N)
    (hr₁ : r₁ < N) (hr₂ : r₂ < N) (h : shift hN (off + r₁) i = shift hN (off + r₂) i) :
    r₁ = r₂ := by
  have hval : (i.val + (off + r₁)) % N = (i.val + (off + r₂)) % N := congrArg Fin.val h
  have h1 : (r₁ + (i.val + off) % N) % N = (r₂ + (i.val + off) % N) % N := by
    have ha : (i.val + (off + r₁)) % N = (r₁ + (i.val + off) % N) % N := by
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, Nat.add_comm]
    have hb : (i.val + (off + r₂)) % N = (r₂ + (i.val + off) % N) % N := by
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, Nat.add_comm]
    rw [← ha, ← hb, hval]
  exact add_mod_cancel hr₁ hr₂ (Nat.mod_lt _ hN) h1

private lemma cdiff_shift {N : ℕ} (hN : 0 < N) (k : ℕ) (hk : k < N) (i : Fin N) :
    cdiff N (i, shift hN k i) = k := by
  simp only [cdiff, shift]
  have hi := i.isLt
  by_cases h : i.val + k < N
  · rw [Nat.mod_eq_of_lt h]
    have h2 : i.val + k + N - i.val = k + N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hmod : (i.val + k) % N = i.val + k - N := by
      have hlt : i.val + k - N < N := by omega
      have hadd : i.val + k = (i.val + k - N) + N := by omega
      conv_lhs => rw [hadd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have h2 : i.val + k - N + N - i.val = k := by omega
    rw [h2, Nat.mod_eq_of_lt hk]

private lemma shift_one_invariant_eq_univ {N : ℕ} (hN : 0 < N) (Y : Finset (Fin N))
    (hne : Y.Nonempty) (hinv : Y.image (shift hN 1) = Y) :
    Y = Finset.univ := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hstep : ∀ k : ℕ, shift hN k j₀ ∈ Y := by
    intro k
    induction k with
    | zero => simpa [shift_zero] using hj₀
    | succ k ih =>
      rw [shift_add hN k 1 j₀, ← hinv]
      exact mem_image_of_mem _ ih
  ext j
  simp only [mem_univ, iff_true]
  let k := (j.val + N - j₀.val) % N
  have hk : shift hN k j₀ = j := by
    ext
    simp only [shift, k]
    have hj := j.isLt
    have hj0 := j₀.isLt
    by_cases h : j₀.val ≤ j.val
    · have h1 : (j.val + N - j₀.val) % N = j.val - j₀.val := by
        have ha : j.val + N - j₀.val = (j.val - j₀.val) + N := by omega
        rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have hb : j₀.val + (j.val - j₀.val) = j.val := by omega
      rw [hb, Nat.mod_eq_of_lt hj]
    · have h1 : (j.val + N - j₀.val) % N = j.val + N - j₀.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have hb : j₀.val + (j.val + N - j₀.val) = j.val + N := by omega
      rw [hb, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [← hk]
  exact hstep k

private lemma sum_range_two_mul (g : ℕ → ℕ) (m : ℕ) :
    ∑ r ∈ range (2 * m), g r = ∑ k ∈ range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, sum_range_succ, sum_range_succ, ih, sum_range_succ, Nat.add_assoc]

private lemma circulant_edgeConn {N d : ℕ} (off : ℕ) (hN : 0 < N) (hNd : d + 1 < N)
    (A : Set (Fin N × Fin N))
    (hA : ∀ (i : Fin N) (r : ℕ), r < d + 1 → (i, shift hN (off + r) i) ∈ A) :
    EdgeConn d (fun z : Fin N × Fin N => s((false, z.1), (true, z.2))) A := by
  classical
  refine (invariant (fun z : Fin N × Fin N => (false, z.1))
    (fun z : Fin N × Fin N => (true, z.2))).mpr ?_
  intro F hF P hp
  by_contra hnot
  let X : Finset (Fin N) := Finset.univ.filter (fun i => P (false, i))
  let Y : Finset (Fin N) := Finset.univ.filter (fun j => P (true, j))
  have hpos : 0 < X.card + Y.card := by
    by_contra h0
    have hX0 : X = ∅ := card_eq_zero.mp (by omega)
    have hY0 : Y = ∅ := card_eq_zero.mp (by omega)
    apply hnot
    intro x y
    have hP : ∀ z : Bool × Fin N, ¬ P z := by
      rintro ⟨b, i⟩ hPi
      cases b with
      | false =>
        have : i ∈ X := mem_filter.mpr ⟨mem_univ _, hPi⟩
        rw [hX0] at this; exact notMem_empty _ this
      | true =>
        have : i ∈ Y := mem_filter.mpr ⟨mem_univ _, hPi⟩
        rw [hY0] at this; exact notMem_empty _ this
    exact ⟨fun hx => (hP x hx).elim, fun hy => (hP y hy).elim⟩
  have hlt : X.card + Y.card < 2 * N := by
    by_contra hge
    have hXc : X.card ≤ N := by simpa using card_le_univ X
    have hYc : Y.card ≤ N := by simpa using card_le_univ Y
    have hXu : X = Finset.univ := eq_univ_of_card X (by simpa using (show X.card = N by omega))
    have hYu : Y = Finset.univ := eq_univ_of_card Y (by simpa using (show Y.card = N by omega))
    apply hnot
    intro x y
    have hP : ∀ z : Bool × Fin N, P z := by
      rintro ⟨b, i⟩
      cases b with
      | false =>
        have : i ∈ X := by rw [hXu]; exact mem_univ _
        exact (mem_filter.mp this).2
      | true =>
        have : i ∈ Y := by rw [hYu]; exact mem_univ _
        exact (mem_filter.mp this).2
    exact ⟨fun _ => hP y, fun _ => hP x⟩
  let f (r : ℕ) : Fin N → Fin N := shift hN (off + r)
  let Xr (r : ℕ) : Finset (Fin N) := X.image (f r)
  let cut (r : ℕ) : Finset (Fin N × Fin N) :=
    (Finset.univ.filter (fun i : Fin N => (i ∈ X) ≠ (f r i ∈ Y))).image (fun i => (i, f r i))
  have hcut_sub : ∀ r ∈ range (d + 1), cut r ⊆ F := by
    intro r hr z hz
    rw [mem_range] at hr
    rcases mem_image.mp hz with ⟨i, hi, rfl⟩
    have hne : (i ∈ X) ≠ (f r i ∈ Y) := (mem_filter.mp hi).2
    by_contra hnotF
    have hiff : P (false, i) ↔ P (true, f r i) := hp (i, f r i) (hA i r hr) hnotF
    apply hne
    exact propext (by simpa [X, Y] using hiff)
  have hcut_disj : Set.PairwiseDisjoint (↑(range (d + 1))) cut := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [mem_coe, mem_range] at hr₁ hr₂
    refine disjoint_left.mpr ?_
    intro z hz₁ hz₂
    rcases mem_image.mp hz₁ with ⟨i₁, _, rfl⟩
    rcases mem_image.mp hz₂ with ⟨i₂, _, heq⟩
    have hi : i₂ = i₁ := congrArg Prod.fst heq
    subst hi
    have hf : f r₂ i₂ = f r₁ i₂ := congrArg Prod.snd heq
    exact hne (shift_ne_of_lt hN off r₁ r₂ i₂ (by omega) (by omega) hf.symm)
  have hsum_le : ∑ r ∈ range (d + 1), (cut r).card ≤ F.card := by
    rw [← card_biUnion hcut_disj]
    exact card_le_card (biUnion_subset.mpr hcut_sub)
  have hXr_card : ∀ r : ℕ, (Xr r).card = X.card := fun r =>
    card_image_of_injective X (shift_injective hN (off + r))
  have hcut_card : ∀ r : ℕ, (cut r).card = (Xr r \ Y).card + (Y \ Xr r).card := by
    intro r
    have hinj : Function.Injective (fun i : Fin N => (i, f r i)) :=
      fun _ _ h => congrArg Prod.fst h
    rw [card_image_of_injective _ hinj]
    have hfi := shift_injective hN (off + r)
    let S₁ := Finset.univ.filter (fun i : Fin N => i ∈ X ∧ f r i ∉ Y)
    let S₂ := Finset.univ.filter (fun i : Fin N => i ∉ X ∧ f r i ∈ Y)
    have hunion : Finset.univ.filter (fun i : Fin N => (i ∈ X) ≠ (f r i ∈ Y)) = S₁ ∪ S₂ := by
      ext i
      simp only [S₁, S₂, mem_union, mem_filter, mem_univ, true_and, ne_eq]
      by_cases h1 : i ∈ X <;> by_cases h2 : f r i ∈ Y <;> simp [h1, h2]
    have hdisj : Disjoint S₁ S₂ := by
      refine disjoint_left.mpr ?_
      intro i h1 h2
      exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
    rw [hunion, card_union_of_disjoint hdisj]
    have h1 : S₁.image (f r) = Xr r \ Y := by
      ext j
      simp only [S₁, Xr, mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro ⟨i, ⟨hiX, hfiY⟩, rfl⟩
        exact ⟨⟨i, hiX, rfl⟩, hfiY⟩
      · rintro ⟨⟨i, hiX, rfl⟩, hfiY⟩
        exact ⟨i, ⟨hiX, hfiY⟩, rfl⟩
    have h2 : S₂.image (f r) = Y \ Xr r := by
      ext j
      simp only [S₂, Xr, mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro ⟨i, ⟨hiX, hfiY⟩, rfl⟩
        refine ⟨hfiY, ?_⟩
        rintro ⟨i', hi'X, heq⟩
        exact hiX (hfi heq ▸ hi'X)
      · rintro ⟨hjY, hjXr⟩
        have hsurj : Function.Surjective (f r) :=
          Finite.injective_iff_surjective.mp hfi
        obtain ⟨i, rfl⟩ := hsurj j
        refine ⟨i, ⟨?_, hjY⟩, rfl⟩
        intro hiX
        exact hjXr ⟨i, hiX, rfl⟩
    rw [← card_image_of_injective S₁ hfi, h1, ← card_image_of_injective S₂ hfi, h2]
  have hge_d : d ≤ ∑ r ∈ range (d + 1), (cut r).card := by
    by_cases hgt : Y.card < X.card
    · have h1 : ∀ r ∈ range (d + 1), 1 ≤ (cut r).card := by
        intro r _
        rw [hcut_card]
        have hsdiff : X.card - Y.card ≤ (Xr r \ Y).card := by
          rw [← hXr_card r]
          exact le_card_sdiff Y (Xr r)
        omega
      calc d ≤ d + 1 := Nat.le_succ d
        _ = ∑ _r ∈ range (d + 1), 1 := by simp
        _ ≤ ∑ r ∈ range (d + 1), (cut r).card := sum_le_sum h1
    · by_cases hlt' : X.card < Y.card
      · have h1 : ∀ r ∈ range (d + 1), 1 ≤ (cut r).card := by
          intro r _
          rw [hcut_card]
          have hsdiff : Y.card - X.card ≤ (Y \ Xr r).card := by
            rw [← hXr_card r]
            exact le_card_sdiff (Xr r) Y
          omega
        calc d ≤ d + 1 := Nat.le_succ d
          _ = ∑ _r ∈ range (d + 1), 1 := by simp
          _ ≤ ∑ r ∈ range (d + 1), (cut r).card := sum_le_sum h1
      · have heq : X.card = Y.card := by omega
        have hXpos : 0 < X.card := by omega
        have hYlt : Y.card < N := by omega
        have hpair : ∀ r : ℕ, 2 ≤ (cut r).card + (cut (r + 1)).card := by
          intro r
          have htwo : ∀ s : ℕ, Xr s ≠ Y → 2 ≤ (cut s).card := by
            intro s hne
            rw [hcut_card]
            have h1 : 1 ≤ (Xr s \ Y).card := by
              by_contra h0
              have hemp : Xr s \ Y = ∅ := card_eq_zero.mp (by omega)
              have hsub : Xr s ⊆ Y := sdiff_eq_empty_iff_subset.mp hemp
              exact hne (eq_of_subset_of_card_le hsub (by rw [hXr_card, heq]))
            have h2 : 1 ≤ (Y \ Xr s).card := by
              by_contra h0
              have hemp : Y \ Xr s = ∅ := card_eq_zero.mp (by omega)
              have hsub : Y ⊆ Xr s := sdiff_eq_empty_iff_subset.mp hemp
              exact hne (eq_of_subset_of_card_le hsub (by rw [hXr_card, heq])).symm
            omega
          by_cases hne1 : Xr r ≠ Y
          · have := htwo r hne1; omega
          · have hne1' : Xr r = Y := not_ne_iff.mp hne1
            have hne2 : Xr (r + 1) ≠ Y := by
              intro h2
              have hshift : Y.image (shift hN 1) = Y := by
                calc Y.image (shift hN 1) = (Xr r).image (shift hN 1) := by rw [hne1']
                  _ = Xr (r + 1) := by
                    simp only [Xr, f, image_image]
                    congr 1
                    funext i
                    exact (shift_add hN (off + r) 1 i).symm
                  _ = Y := h2
              have hYne : Y.Nonempty := card_pos.mp (by omega)
              have hYu : Y = Finset.univ := shift_one_invariant_eq_univ hN Y hYne hshift
              have hYc : Y.card = N := by simp [hYu]
              omega
            have := htwo (r + 1) hne2; omega
        let m := (d + 1) / 2
        have h2m_le : 2 * m ≤ d + 1 := by omega
        have hd_le : d ≤ 2 * m := by omega
        calc d ≤ 2 * m := hd_le
          _ = ∑ _k ∈ range m, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ k ∈ range m, ((cut (2 * k)).card + (cut (2 * k + 1)).card) :=
            sum_le_sum (fun k _ => hpair (2 * k))
          _ = ∑ r ∈ range (2 * m), (cut r).card := (sum_range_two_mul (fun r => (cut r).card) m).symm
          _ ≤ ∑ r ∈ range (d + 1), (cut r).card :=
            sum_le_sum_of_subset (range_mono h2m_le)
  omega

end OMA.P_opg_partitioning_edge_connectivity_R2_H2_R1_H1

theorem OMA.solution : OMA.R_opg_partitioning_edge_connectivity_R2_H2_R1.H1 := by
  intro a b ha hab
  let N := a + b + 2
  have hN : 0 < N := by omega
  let U : Set (Fin N × Fin N) := { z | OMA.P_opg_partitioning_edge_connectivity_R2_H2_R1_H1.cdiff N z < a + 1 }
  refine ⟨U, ?_, ?_⟩
  · refine OMA.P_opg_partitioning_edge_connectivity_R2_H2_R1_H1.circulant_edgeConn 0 hN
      (by omega) U ?_
    intro i r hr
    show OMA.P_opg_partitioning_edge_connectivity_R2_H2_R1_H1.cdiff N
      (i, OMA.P_opg_partitioning_edge_connectivity_R2_H2_R1_H1.shift hN (0 + r) i) < a + 1
    rw [Nat.zero_add, OMA.P_opg_partitioning_edge_connectivity_R2_H2_R1_H1.cdiff_shift hN r (by omega) i]
    exact hr
  · refine OMA.P_opg_partitioning_edge_connectivity_R2_H2_R1_H1.circulant_edgeConn (a + 1) hN
      (by omega) Uᶜ ?_
    intro i r hr
    show ¬ OMA.P_opg_partitioning_edge_connectivity_R2_H2_R1_H1.cdiff N
      (i, OMA.P_opg_partitioning_edge_connectivity_R2_H2_R1_H1.shift hN (a + 1 + r) i) < a + 1
    rw [OMA.P_opg_partitioning_edge_connectivity_R2_H2_R1_H1.cdiff_shift hN (a + 1 + r) (by omega) i]
    omega
