import OMAStatements.S_mo_509800
import Mathlib

/-!
Credit: @bigdegenenergy.

The proved special case is invariable generation of solvable groups.
The remaining construction is stated as a chain of finite p-groups. Its
subgroup-control condition asks for a derived-length bound along each
subchain that omits a common element; the bound may depend on the subchain.
-/

namespace OMA.R_mo_509800_R1

open OMA.S_mo_509800 (InvariablyGenerated)
open scoped commutatorElement

/-- Solvability rules out a proper subgroup meeting every conjugacy class. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Group.IsSolvable G → InvariablyGenerated G

/-- Finite-stage construction with commutator containment, conjugacy into
an omitted-element subchain, and bounded derived lengths on proper subchains. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (G : Type) (_ : Group G)
      (P B : ℕ → Subgroup G) (a : G),
    Monotone P ∧ Monotone B ∧ (∀ x : G, ∃ n, x ∈ P n) ∧
    (∀ n, Finite (P n) ∧ IsPGroup p (P n)) ∧
    (∀ n, B n ≤ P n) ∧ (∀ n, a ∉ B n) ∧
    (∀ n, P n ≤ ⁅P (n + 1), P (n + 1)⁆) ∧
    (∀ n (x : G), x ∈ P n →
      ∃ g ∈ P (n + 1), g⁻¹ * x * g ∈ B (n + 1)) ∧
    ∀ Q : ℕ → Subgroup G, Monotone Q → (∀ n, Q n ≤ P n) →
      (∃ b : G, ∀ n, b ∉ Q n) → ∃ d : ℕ, ∀ n, derivedSeries (Q n) d = ⊥

lemma factor_of_cover {G : Type*} [Group G] {D H : Subgroup G}
    (cover : ∀ x ∈ D, ∃ g ∈ D, g⁻¹ * x * g ∈ H) {x : G} (hx : x ∈ D) :
    ∃ c ∈ ⁅D, D⁆, ∃ h ∈ H, c * h = x := by
  obtain ⟨g, hg, hh⟩ := cover x hx
  have hD : g⁻¹ * x * g ∈ D := D.mul_mem (D.mul_mem (D.inv_mem hg) hx) hg
  refine ⟨⁅g, g⁻¹ * x * g⁆, Subgroup.commutator_mem_commutator hg hD,
    g⁻¹ * x * g, hh, ?_⟩
  rw [commutatorElement_def]
  group

/-- A conjugacy-covering subgroup meets the derived terms in covering
subgroups. At the trivial term one can then ascend back to the whole group. -/
theorem solvable_ig : H1 := by
  classical
  intro G inst hsol H hH
  by_contra! cover
  have covers : ∀ n (x : G), x ∈ derivedSeries G n →
      ∃ g ∈ derivedSeries G n, g⁻¹ * x * g ∈ H := by
    intro n
    induction n with
    | zero =>
        intro x _
        obtain ⟨g, hg⟩ := cover x
        exact ⟨g, by simp [derivedSeries_zero], hg⟩
    | succ n ih =>
        intro x hx
        obtain ⟨g, hg, hconj⟩ := ih x (derivedSeries_antitone G (Nat.le_succ n) hx)
        obtain ⟨c, hc, h, hh, he⟩ := factor_of_cover ih hg
        refine ⟨c, by simpa only [derivedSeries_succ] using hc, ?_⟩
        have he' : c⁻¹ * x * c = h * (g⁻¹ * x * g) * h⁻¹ := by
          rw [← he]
          group
        rw [he']
        exact H.mul_mem (H.mul_mem hh hconj) (H.inv_mem hh)
  have ascend : ∀ n, derivedSeries G n ≤ H → derivedSeries G 0 ≤ H := by
    intro n
    induction n with
    | zero => exact fun h => h
    | succ n ih =>
        intro hs
        apply ih
        intro x hx
        obtain ⟨c, hc, h, hh, he⟩ := factor_of_cover (covers n) hx
        rw [← he]
        exact H.mul_mem (hs (by simpa only [derivedSeries_succ] using hc)) hh
  obtain ⟨d, hd⟩ := (Group.isSolvable_def G).mp hsol
  have hle := ascend d (by rw [hd]; exact bot_le)
  rw [derivedSeries_zero] at hle
  exact hH (top_le_iff.mp hle)

private lemma commutator_iSup_chain {G : Type*} [Group G]
    (D : ℕ → Subgroup G) (hD : Monotone D) :
    ⁅⨆ n, D n, ⨆ n, D n⁆ = ⨆ n, ⁅D n, D n⁆ := by
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro x hx y hy
    obtain ⟨i, hi⟩ := (Subgroup.mem_iSup_of_directed hD.directed_le).mp hx
    obtain ⟨j, hj⟩ := (Subgroup.mem_iSup_of_directed hD.directed_le).mp hy
    exact le_iSup (fun n => ⁅D n, D n⁆) (max i j)
      (Subgroup.commutator_mem_commutator
        (hD (le_max_left i j) hi) (hD (le_max_right i j) hj))
  · exact iSup_le fun n => Subgroup.commutator_mono (le_iSup D n) (le_iSup D n)

private lemma derivedStage_mono {G : Type*} [Group G] {A B : Subgroup G}
    (h : A ≤ B) (d : ℕ) :
    (derivedSeries A d).map A.subtype ≤ (derivedSeries B d).map B.subtype := by
  induction d with
  | zero => simpa only [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype] using h
  | succ d ih =>
      simpa only [derivedSeries_succ, Subgroup.map_commutator] using
        Subgroup.commutator_mono ih ih

private lemma map_derivedSeries_chain {G : Type*} [Group G] (K : Subgroup G)
    (Q : ℕ → Subgroup G) (hQ : Monotone Q) (hK : (⨆ n, Q n) = K) (d : ℕ) :
    (derivedSeries K d).map K.subtype = ⨆ n, (derivedSeries (Q n) d).map (Q n).subtype := by
  induction d with
  | zero => simpa only [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype] using hK.symm
  | succ d ih =>
      simp only [derivedSeries_succ, Subgroup.map_commutator, ih]
      exact commutator_iSup_chain _ (fun _ _ hij => derivedStage_mono (hQ hij) d)

/-- Exhaustion gives local finiteness and the p-power condition. The two
stage-to-stage conditions give perfectness and a proper conjugacy cover.
The bounded derived series on intersections with the stages give H1's
solvability hypothesis for every proper subgroup. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_509800.main := by
  classical
  intro h1 h2 p hp
  obtain ⟨G, inst, P, B, a, hP, hB, hexh, hfinite, _, ha, hcomm, hconj, hcontrol⟩ := h2 p hp
  refine ⟨G, inst, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨S, rfl⟩ := hK
    have dir : Directed (· ⊆ ·) (fun n => (P n : Set G)) := hP.directed_le
    obtain ⟨n, hn⟩ := dir.exists_mem_subset_of_finset_subset_biUnion
      (s := S) (fun x _ => Set.mem_iUnion.mpr (hexh x))
    let : Finite (P n) := (hfinite n).1
    exact Finite.of_injective _ (Subgroup.inclusion_injective ((Subgroup.closure_le (P n)).mpr hn))
  · refine ⟨top_unique ?_⟩
    intro x _
    obtain ⟨n, hn⟩ := hexh x
    change x ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆
    exact Subgroup.commutator_mono le_top le_top (hcomm n hn)
  · apply isPGroup_iff_pow_pow_eq_one.mpr
    intro x
    obtain ⟨n, hn⟩ := hexh x
    obtain ⟨k, hk⟩ := (hfinite n).2.exists_pow_pow_eq_one ⟨x, hn⟩
    exact ⟨k, congrArg (fun y : P n => (y : G)) hk⟩
  · intro hIG
    have hproper : (⨆ n, B n) ≠ (⊤ : Subgroup G) := by
      intro he
      have hmem : a ∈ ⨆ n, B n := by simp [he]
      obtain ⟨n, hn⟩ := (Subgroup.mem_iSup_of_directed hB.directed_le).mp hmem
      exact ha n hn
    obtain ⟨x, hx⟩ := hIG (⨆ n, B n) hproper
    obtain ⟨n, hn⟩ := hexh x
    obtain ⟨g, _, hg⟩ := hconj n x hn
    exact hx g (le_iSup B (n + 1) hg)
  · intro K hK
    apply h1 K
    let Q : ℕ → Subgroup G := fun n => P n ⊓ K
    have hQ : Monotone Q := fun _ _ hij => inf_le_inf (hP hij) le_rfl
    have hsup : (⨆ n, Q n) = K := by
      apply le_antisymm (iSup_le fun _ => inf_le_right)
      intro x hx
      obtain ⟨n, hn⟩ := hexh x
      exact le_iSup Q n ⟨hn, hx⟩
    obtain ⟨b, hb⟩ : ∃ b : G, b ∉ K := by
      by_contra! h
      exact hK (top_unique fun x _ => h x)
    obtain ⟨d, hd⟩ := hcontrol Q hQ (fun _ => inf_le_left) ⟨b, fun _ h => hb h.2⟩
    have hmap := map_derivedSeries_chain K Q hQ hsup d
    simp only [hd, Subgroup.map_bot, iSup_const] at hmap
    apply (Group.isSolvable_def K).mpr
    refine ⟨d, le_antisymm ?_ bot_le⟩
    intro x hx
    have hx' : (x : G) ∈ (derivedSeries K d).map K.subtype := ⟨x, hx, rfl⟩
    rw [hmap, Subgroup.mem_bot] at hx'
    exact Subgroup.mem_bot.mpr (Subtype.ext hx')

end OMA.R_mo_509800_R1
