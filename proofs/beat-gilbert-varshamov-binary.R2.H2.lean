import OMAReductions.R_beat_gilbert_varshamov_binary_R2

/-
Proof of `beat-gilbert-varshamov-binary.R2.H2` (finite expurgation of high-degree centers).

Given a nonempty finite family `U` of binary words of length `n` with average Hamming-ball
size at most `L` (`∑ x ∈ U, |{y ∈ U | hammingDist x y < d}| ≤ |U| * L`, `L > 0`), let
`F = {x ∈ U | |{y ∈ U | hammingDist x y < d}| ≤ 2 * L}` and `B = U \ F`.
Every `x ∈ B` has ball size at least `2 * L + 1`, so
`(2 * L) * |B| ≤ (2 * L + 1) * |B| ≤ ∑ x ∈ B, deg_U(x) ≤ ∑ x ∈ U, deg_U(x) ≤ |U| * L`,
hence `2 * |B| ≤ |U|` and `|U| ≤ 2 * |F|`. Since `F ⊆ U`, every `x ∈ F` also has
`|{y ∈ F | hammingDist x y < d}| ≤ |{y ∈ U | hammingDist x y < d}| ≤ 2 * L`.
-/

theorem OMA.solution : OMA.R_beat_gilbert_varshamov_binary_R2.H2 := by
  classical
  intro n d U L _hU hL hsum
  let deg : (Fin n → Fin 2) → ℕ := fun x => (U.filter (fun y => hammingDist x y < d)).card
  let F : Finset (Fin n → Fin 2) := U.filter (fun x => deg x ≤ 2 * L)
  let B : Finset (Fin n → Fin 2) := U.filter (fun x => ¬ deg x ≤ 2 * L)
  have hFsub : F ⊆ U := Finset.filter_subset _ U
  have hBsub : B ⊆ U := Finset.filter_subset _ U
  have hpart : F.card + B.card = U.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hBsum : B.card * (2 * L + 1) ≤ ∑ x ∈ B, deg x := by
    calc
      B.card * (2 * L + 1) = ∑ _x ∈ B, (2 * L + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ B, deg x := by
        apply Finset.sum_le_sum
        intro x hx
        have hgt : ¬ deg x ≤ 2 * L := (Finset.mem_filter.mp hx).2
        omega
  have hBsum_le : ∑ x ∈ B, deg x ≤ ∑ x ∈ U, deg x :=
    Finset.sum_le_sum_of_subset hBsub
  have hcard : U.card ≤ 2 * F.card := by
    have h1 : B.card * (2 * L + 1) ≤ U.card * L := le_trans (le_trans hBsum hBsum_le) hsum
    have h2 : B.card * (2 * L) ≤ U.card * L :=
      le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) h1
    have h3 : (2 * B.card) * L ≤ U.card * L := by
      calc (2 * B.card) * L = B.card * (2 * L) := by ring
        _ ≤ U.card * L := h2
    have h4 : 2 * B.card ≤ U.card := Nat.le_of_mul_le_mul_right h3 hL
    omega
  refine ⟨F, hFsub, hcard, ?_⟩
  intro x hx
  have hdeg : deg x ≤ 2 * L := (Finset.mem_filter.mp hx).2
  have hsub : F.filter (fun y => hammingDist x y < d) ⊆ U.filter (fun y => hammingDist x y < d) :=
    Finset.filter_subset_filter _ hFsub
  exact le_trans (Finset.card_le_card hsub) hdeg
