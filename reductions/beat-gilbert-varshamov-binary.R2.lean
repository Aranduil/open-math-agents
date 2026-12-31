import OMAStatements.S_beat_gilbert_varshamov_binary

-- Reduction beat-gilbert-varshamov-binary.R2
-- Credit: @TheBeems
-- Gilbert covering inside an arbitrary host family. Unlike R1, the host
-- need not be separated. Its local list bound is charged against its size.
namespace OMA.R_beat_gilbert_varshamov_binary_R2
open OMA.S_beat_gilbert_varshamov_binary (Word dOf A2)

-- Average closed list size at most L (including each center).
def H1 : Prop :=
  ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ ε > (0 : ℝ),
    ∃ᶠ (n : ℕ) in Filter.atTop, ∃ (U : Finset ((Fin n → Fin 2))) (L : ℕ),
      U.Nonempty ∧ 0 < L ∧ 0 < dOf δ n ∧
      (∑ x ∈ U, (U.filter (fun y => hammingDist x y < dOf δ n)).card) ≤ U.card * L ∧
      (1 / (n : ℝ)) * Real.logb 2 ((U.card : ℝ) / (4 * L)) ≥ 1 - (-(δ * Real.logb 2 δ + (1 - δ) * Real.logb 2 (1 - δ))) + ε

-- Finite expurgation: discard centers with list size greater than twice the bound.
def H2 : Prop :=
  ∀ (n d : ℕ) (U : Finset ((Fin n → Fin 2))) (L : ℕ), U.Nonempty → 0 < L →
    (∑ x ∈ U, (U.filter (fun y => hammingDist x y < d)).card) ≤ U.card * L →
    ∃ F : Finset ((Fin n → Fin 2)), F ⊆ U ∧ U.card ≤ 2 * F.card ∧
      ∀ x ∈ F, (F.filter (fun y => hammingDist x y < d)).card ≤ 2 * L

theorem main : H1 → H2 → type_of% @OMA.S_beat_gilbert_varshamov_binary.main := by
  classical
  rintro ⟨δ, hδ, ε, hε, h⟩ trim
  refine ⟨δ, hδ, ε, hε, h.mono ?_⟩
  rintro n ⟨U, L, hU, hL, hd, avg, rate⟩
  obtain ⟨F, _, half, cap⟩ := trim n (dOf δ n) U L hU hL avg
  let d := dOf δ n
  let good := fun S : Finset ((Fin n → Fin 2)) =>
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → hammingDist u v ≥ d
  let P := F.powerset.filter good
  have hP : P.Nonempty := ⟨∅, by simp [P, good]⟩
  obtain ⟨S, hS, maximal⟩ := Finset.exists_max_image P Finset.card hP
  have sub : S ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have sep : good S := (Finset.mem_filter.mp hS).2
  let ball := fun x : (Fin n → Fin 2) => F.filter (fun y => hammingDist x y < d)
  have cover : F ⊆ S.biUnion ball := by
    intro y hy
    by_contra hn
    have far : ∀ x ∈ S, d ≤ hammingDist x y := by
      intro x hx
      exact le_of_not_gt fun hxy => hn (Finset.mem_biUnion.mpr
        ⟨x, hx, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩)
    have fresh : y ∉ S := by
      intro hys
      have b := far y hys
      have pos : 0 < d := hd
      have hzero : hammingDist y y = 0 := by simp [hammingDist]
      exact (not_le_of_gt pos) (b.trans_eq hzero)
    have ins : insert y S ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy sub), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haS
      · rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact (hab rfl).elim
        · rw [hammingDist_comm a b]
          exact far b hbS
      · rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact far a haS
        · exact sep a haS b hbS hab
    have hm := maximal (insert y S) ins
    rw [Finset.card_insert_of_notMem fresh] at hm
    omega
  have count : F.card ≤ S.card * (2 * L) :=
    (Finset.card_le_card cover).trans
      (Finset.card_biUnion_le_card_mul S ball (2 * L) (fun x hx => cap x (sub hx)))
  have size : U.card ≤ S.card * (4 * L) := by
    calc
      _ ≤ 2 * F.card := half
      _ ≤ 2 * (S.card * (2 * L)) := Nat.mul_le_mul_left 2 count
      _ = _ := by ring
  have hl : 0 < 4 * (L : ℝ) := by positivity
  have ratio : (U.card : ℝ) / (4 * L) ≤ (S.card : ℝ) := by
    apply (div_le_iff₀ hl).mpr
    exact_mod_cast size
  have upper : (S.card : ℝ) ≤ A2 n d := by
    letI : Fintype (Word n) := by unfold Word; infer_instance
    unfold A2
    apply le_csSup
    · refine ⟨(Fintype.card (Word n) : ℝ), ?_⟩
      rintro _ ⟨T, rfl, _⟩
      exact_mod_cast Finset.card_le_univ T
    · exact ⟨S, rfl, sep⟩
  have hf : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU
  exact le_trans rate (mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hf hl)
      (ratio.trans upper)) (by positivity))

end OMA.R_beat_gilbert_varshamov_binary_R2
