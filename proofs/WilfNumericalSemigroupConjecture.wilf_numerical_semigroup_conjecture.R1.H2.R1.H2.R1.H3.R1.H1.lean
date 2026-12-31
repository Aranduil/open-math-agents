import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H1
/- Adapted from the merged proof of R1.H2.R2.H2 by @ASamSam, including
   the low dimension argument by @irwincollin. WilfPairs below extends
   the range using a progression count. The split counting approach is
   inspired by J. Collier, Hexagon 2612.01104. -/
/-
Wilf's inequality `c ≤ e · n` for numerical semigroups with `2 e < m ≤ 3 e` (and `3 m < c`), following
S. Eliahou, *A graph-theoretic approach to Wilf's conjecture*, Electron. J. Combin. 27(2) (2020), P2.15.

Here `X` the nonzero Apéry elements of `m`, `X ∩ D` those that are sums of two elements of `X`
(`NA`, of size `a = m − e`), `δ` the depth, `q = ⌈c / m⌉`, `ρ = q m − c`, `τ = Σ_X δ`.
Since `n = q + τ`, the goal is `q a ≤ e τ + ρ` (`wilf_of_W`). Edges of Eliahou's graph are pairs
`x, y ∈ X` with `x + y ∈ X`; an edge has `δ x + δ y ≥ q − 1` (`edge_bound`), and the weights of weak
edges (`= q − 1`) are distinct elements of `[c + m − ρ, c + m)`, so at most `ρ` (`card_weak_le`).
* `e ≤ 3`: Fröberg–Gottlieb–Häggkvist, the merged proof by @irwincollin (namespace `WilfProof`).
* `τ ≥ 2 q`: immediate from `a ≤ 2 e`.  Otherwise `q ≥ 4`, `e ≥ 4`, `a ≥ 5`, `τ ≤ 2 q − 1` (`core`).
* Every edge through one vertex `x` or a loop (`case_gstar`): a decomposable vertex is `2x`, `3x` or `2t`
  with `t` loopy, so `e ≥ n − ℓ` and `a ≤ n + ℓ` (`gstar_VD`, `gstar_e`, `gstar_NA`); `ℓ ≤ 3` loops.
* Two disjoint true edges (`case_TT`, Eliahou's `k = 4`): `n ≤ 5`, at most 6 normal weights, and a
  decomposable vertex `u` can be removed without losing weights except `3w` for `u = 2w`
  (`NA_sub_dv`, in place of Eliahou's Props. 65–66).
* All true edges in a triangle (`case_tri`): `n ≤ 4`, `a ≤ 7`.
The weight count over all weak edges (not only active ones) replaces Eliahou's normality `ν`.
The sections `WilfProof` and `SammartanoWilf` are shared with the proof of `R1.H2.R2.H1`.
-/
namespace WilfProof

open AddSubmonoid WilfNumericalSemigroupConjecture

private def atoms (S : AddSubmonoid ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ∈ S ∧ ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v}

private lemma atom_ind {S : AddSubmonoid ℕ} {P : ℕ → Prop} (hz : P 0) (ha : ∀ x ∈ atoms S, P x)
    (hadd : ∀ u v, P u → P v → P (u + v)) : ∀ x ∈ S, P x := fun x => by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases h0 : x = 0; · exact h0 ▸ hz
    by_cases hd : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∈ S ∧ v ∈ S ∧ x = u + v
    · obtain ⟨u, v, _, _, hus, hvs, rfl⟩ := hd
      exact hadd u v (ih u (by omega) hus) (ih v (by omega) hvs)
    · exact ha x ⟨by omega, hx, hd⟩

private def peak (S : AddSubmonoid ℕ) (f : ℕ) : Prop := f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S

private lemma count_peaks {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (P : Finset ℕ) (hP : ∀ f, peak S f → f ∈ P) : S.conductor ≤ (P.card + 1) * sporadicCount S := by
  classical
  let A := (Finset.range S.conductor).filter (· ∈ S)
  let B := (Finset.range S.conductor).filter (· ∉ S)
  have bound (x : ℕ) (hx : x ∉ S) : x < S.conductor := lt_of_not_ge fun h => hx (hS.mem_of_conductor_le h)
  have hcover : B ⊆ (P ×ˢ A).image fun t => t.1 - t.2 := fun g hg => by
    have hgn : g ∉ S := (Finset.mem_filter.1 hg).2
    let T := (Finset.range S.conductor).filter fun s => s ∈ S ∧ g + s ∉ S
    have hT : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := bound g hgn; omega), S.zero_mem, by simpa using hgn⟩⟩
    let m := T.max' hT
    obtain ⟨hm, hmS, hgm⟩ := Finset.mem_filter.1 (T.max'_mem hT)
    have hpk : peak S (g + m) := ⟨hgm, fun s hs hpos => by
      by_contra hbad
      have := T.le_max' (m + s) (Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by have := bound _ hbad; omega), S.add_mem hmS hs, by simpa [Nat.add_assoc] using hbad⟩)
      omega⟩
    exact Finset.mem_image.2 ⟨(g + m, m), Finset.mem_product.2 ⟨hP _ hpk, Finset.mem_filter.2 ⟨hm, hmS⟩⟩, by omega⟩
  have hcard : B.card ≤ P.card * A.card :=
    (Finset.card_le_card hcover).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hsum : A.card + B.card = S.conductor := by
    simpa [A, B] using (Finset.range S.conductor).card_filter_add_card_filter_not (· ∈ S)
  change S.conductor ≤ (P.card + 1) * A.card
  rw [Nat.add_mul, Nat.one_mul]; omega

private def corner (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop := D i j ∧ ¬ D (i + 1) j ∧ ¬ D i (j + 1)
private def notch (D : ℕ → ℕ → Prop) (i j : ℕ) : Prop := ¬ D (i + 1) (j + 1) ∧ D i (j + 1) ∧ D (i + 1) j

private lemma corner_bound (D : ℕ → ℕ → Prop)
    (down : ∀ {i j k l}, i ≤ k → j ≤ l → D k l → D i j)
    (unique : ∀ {i j k l}, notch D i j → notch D k l → i = k) :
    ∃ T : Finset (ℕ × ℕ), T.card ≤ 2 ∧ ∀ i j, corner D i j → (i, j) ∈ T := by
  classical
  have height {i j l} (h : corner D i j) (h' : corner D i l) : j = l := by
    rcases lt_trichotomy j l with hlt | rfl | hgt
    · exact (h.2.2 (down le_rfl hlt h'.1)).elim
    · rfl
    · exact (h'.2.2 (down le_rfl hgt h.1)).elim
  have step {i j k l} (h : corner D i j) (h' : corner D k l) (hlt : i < k) : ∃ u, notch D i u := by
    have hex : ∃ u, ¬ D (i + 1) u := ⟨j, h.2.1⟩
    have hf := Nat.find_spec hex
    have hp : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 => hf (h0 ▸ down hlt (Nat.zero_le _) h'.1)
    have hj := Nat.find_min' hex h.2.1
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact ⟨u, by simpa [hu] using hf, down le_rfl (by omega) h.1, of_not_not (Nat.find_min hex (by omega))⟩
  by_cases h : ∃ i j, corner D i j
  · let i := Nat.find h
    obtain ⟨j, hj⟩ := Nat.find_spec h
    have hmin {k l} (hk : corner D k l) : i ≤ k := Nat.find_min' h ⟨l, hk⟩
    by_cases hnext : ∃ k l, i < k ∧ corner D k l
    · obtain ⟨k, l, hik, hl⟩ := hnext
      obtain ⟨u, hu⟩ := step hj hl hik
      have last {t v s w} (ht : i < t) (hv : corner D t v) (hw : corner D s w) : s ≤ t := by
        by_contra! hts; obtain ⟨_, hu'⟩ := step hv hw hts; exact ht.ne (unique hu hu')
      refine ⟨{(i, j), (k, l)}, (Finset.card_insert_le _ _).trans (by simp), fun s w hw => ?_⟩
      by_cases his : i = s
      · subst s; simp [height hj hw]
      · have hs : i < s := lt_of_le_of_ne (hmin hw) his
        have : s = k := le_antisymm (last hik hl hw) (last hs hw hl)
        subst s; simp [height hl hw]
    · refine ⟨{(i, j)}, by simp, fun s w hw => ?_⟩
      have : i = s := by by_contra hne; exact hnext ⟨s, w, lt_of_le_of_ne (hmin hw) hne, hw⟩
      subst s; simp [height hj hw]
  · exact ⟨∅, by simp, fun i j hj => (h ⟨i, j, hj⟩).elim⟩

private def standard (a b c i j : ℕ) : Prop :=
  ¬ ∃ t u v : ℕ, i * b + j * c = t * a + u * b + v * c ∧ (0 < t ∨ u < i)

private lemma standard_down {a b c i j k l : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (h : standard a b c k l) : standard a b c i j := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj
  rintro ⟨t, u, v, he, ht⟩
  exact h ⟨t, u + p, v + q, by simp only [Nat.add_mul]; omega, by omega⟩

private lemma notch_unique {a b c i j k l : ℕ}
    (h : notch (standard a b c) i j) (h' : notch (standard a b c) k l) : i = k := by
  classical
  have nmult {x y : ℕ} (hn : notch (standard a b c) x y) : ∃ t, (x + 1) * b + (y + 1) * c = t * a := by
    obtain ⟨t, u, v, he, ht⟩ := Classical.not_not.1 hn.1
    cases u with
    | succ u => exact (hn.2.1 ⟨t, u, v, by simp only [Nat.succ_mul] at he ⊢; omega, by omega⟩).elim
    | zero => cases v with
      | zero => exact ⟨t, by simpa using he⟩
      | succ v => exact (hn.2.2 ⟨t, 0, v, by simp only [Nat.succ_mul, Nat.zero_mul, Nat.add_zero] at he ⊢; omega, by omega⟩).elim
  have noright {x y z w : ℕ} (hx : notch (standard a b c) x y) (hz : notch (standard a b c) z w)
      (hxz : x < z) : False := by
    have hwy : w < y := by
      by_contra! hle; exact hx.1 (standard_down (by omega) (by omega) hz.2.1)
    obtain ⟨t, ht⟩ := nmult hx; obtain ⟨s, hs⟩ := nmult hz
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hxz.le; obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hwy.le
    have hbal : p * b + t * a = q * c + s * a := by
      rw [hp] at hs; rw [hq] at ht; simp only [Nat.add_mul, Nat.one_mul] at ht hs; omega
    have hpb := standard_down (by omega : p ≤ z) (Nat.zero_le _) hz.2.1
    have hqc := standard_down (Nat.zero_le _) (by omega : q ≤ y) hx.2.2
    by_cases hts : t ≤ s
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hts
      rw [hd, Nat.add_mul] at hbal
      exact hpb ⟨d, 0, q, by simp only [Nat.zero_mul, Nat.add_zero]; omega, Or.inr (by omega)⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
      rw [hd, Nat.add_mul] at hbal
      exact hqc ⟨d, p, 0, by simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]; omega, Or.inl (by omega)⟩
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · exact (noright h h' hlt).elim
  · rfl
  · exact (noright h' h hgt).elim

private lemma mul_mem {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S) (k : ℕ) : k * a ∈ S := by
  simpa using S.nsmul_mem ha k

private lemma gap_coeff_zero {S : AddSubmonoid ℕ} {f a k z : ℕ}
    (hf : f ∉ S) (ha : a ∈ S) (hz : z ∈ S) (he : f + a = k * a + z) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k => rw [Nat.succ_mul] at he; exact (hf ((show f = k * a + z by omega) ▸ S.add_mem (mul_mem ha k) hz)).elim

theorem main : ∀ {S : AddSubmonoid ℕ}, S.IsNumericalSemigroup → S.embeddingDim ≤ 3 →
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  classical
  intro S hS he
  have hfin : (atoms S).Finite := (Set.finite_Iio (2 * (S.conductor + 1))).subset fun x hx => by
    by_contra h; simp only [Set.mem_Iio, not_lt] at h
    exact hx.2.2 ⟨S.conductor + 1, x - (S.conductor + 1), by omega, by omega,
      hS.mem_of_conductor_le (by omega), hS.mem_of_conductor_le (by omega), by omega⟩
  change (atoms S).ncard ≤ 3 at he
  have nz : (atoms S).ncard ≠ 0 := fun h => by
    have hn := (Set.ncard_eq_zero hfin).1 h
    have : S.conductor + 1 = 0 := atom_ind (P := (· = 0)) rfl (fun _ hx => by simp [hn] at hx) (by intros; omega)
      (S.conductor + 1) (hS.mem_of_conductor_le (by omega))
    omega
  rcases (show (atoms S).ncard = 1 ∨ (atoms S).ncard = 2 ∨ (atoms S).ncard = 3 by omega) with h | h | h
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h
    have hm : a ∈ atoms S := by simp [ha]
    have hd : ∀ x ∈ S, a ∣ x := atom_ind (dvd_zero _)
      (fun t ht => by simp [show t = a by simpa [ha] using ht]) fun _ _ => dvd_add
    have hone : 1 ∈ S := (Nat.eq_one_of_dvd_one <|
      (Nat.dvd_add_iff_right (hd _ (hS.mem_of_conductor_le le_rfl))).2
        (hd _ (hS.mem_of_conductor_le (by omega)))) ▸ hm.2.1
    have h0 : S.conductor = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le fun n _ => by simpa using S.nsmul_mem hone n)
    simp [h0]
  · obtain ⟨a, b, _, hab⟩ := Set.ncard_eq_two.1 h
    have ha : a ∈ atoms S := by simp [hab]
    have hb : b ∈ atoms S := by simp [hab]
    have gen : ∀ x ∈ S, ∃ k i : ℕ, x = k * a + i * b := atom_ind ⟨0, 0, by simp⟩
      (fun x hx => by rcases (by simpa [hab] using hx : x = a ∨ x = b) with rfl | rfl
                      · exact ⟨1, 0, by simp⟩
                      · exact ⟨0, 1, by simp⟩)
      fun _ _ ⟨k, i, h1⟩ ⟨l, j, h2⟩ => ⟨k + l, i + j, by rw [h1, h2]; ring⟩
    change S.conductor ≤ (atoms S).ncard * sporadicCount S; rw [h]
    by_cases hex : ∃ f, peak S f
    · obtain ⟨f, hf⟩ := hex
      have huniq {g : ℕ} (hg : peak S g) : g = f := by
        have rep (x : ℕ) (hx : peak S x) : ∃ i, x + a = i * b := by
          obtain ⟨k, i, he⟩ := gen _ (hx.2 _ ha.2.1 ha.1)
          exact ⟨i, by simpa [gap_coeff_zero hx.1 ha.2.1 (mul_mem hb.2.1 i) he] using he⟩
        have cmp {x y i j : ℕ} (hx : peak S x) (hy : peak S y) (ex : x + a = i * b)
            (ey : y + a = j * b) (hle : i ≤ j) : x = y := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [Nat.add_mul] at ey
          by_contra hne; exact hy.1 ((show y = x + d * b by omega) ▸ hx.2 _ (mul_mem hb.2.1 d) (by omega))
        obtain ⟨i, hi⟩ := rep g hg; obtain ⟨j, hj⟩ := rep f hf
        rcases le_total i j with hij | hji
        · exact cmp hg hf hi hj hij
        · exact (cmp hf hg hj hi hji).symm
      simpa using count_peaks hS {f} fun g hg => Finset.mem_singleton.2 (huniq hg)
    · have := count_peaks hS ∅ fun g hg => (hex ⟨g, hg⟩).elim
      simp at this; omega
  · obtain ⟨a, b, c, _, _, _, habc⟩ := Set.ncard_eq_three.1 h
    have ha : a ∈ atoms S := by simp [habc]
    have hb : b ∈ atoms S := by simp [habc]
    have hc : c ∈ atoms S := by simp [habc]
    have gen : ∀ x ∈ S, ∃ k i j : ℕ, x = k * a + i * b + j * c := atom_ind ⟨0, 0, 0, by simp⟩
      (fun x hx => by rcases (by simpa [habc] using hx : x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
                      · exact ⟨1, 0, 0, by simp⟩
                      · exact ⟨0, 1, 0, by simp⟩
                      · exact ⟨0, 0, 1, by simp⟩)
      fun _ _ ⟨k, i, j, h1⟩ ⟨l, u, v, h2⟩ => ⟨k + l, i + u, j + v, by rw [h1, h2]; ring⟩
    change S.conductor ≤ (atoms S).ncard * sporadicCount S; rw [h]
    obtain ⟨T, hcard, hT⟩ := corner_bound (standard a b c) standard_down notch_unique
    let val (p : ℕ × ℕ) := p.1 * b + p.2 * c - a
    have hpk := count_peaks hS (T.image val) fun f hf => by
      have hex : ∃ i j, f + a = i * b + j * c := by
        obtain ⟨k, i, j, he⟩ := gen _ (hf.2 _ ha.2.1 ha.1); rw [Nat.add_assoc] at he
        exact ⟨i, j, by simpa [gap_coeff_zero hf.1 ha.2.1 (S.add_mem (mul_mem hb.2.1 i) (mul_mem hc.2.1 j)) he] using he⟩
      obtain ⟨j, he⟩ := Nat.find_spec hex
      set i := Nat.find hex
      have hcor : corner (standard a b c) i j := ⟨
        fun ⟨t, u, v, eqn, ht⟩ => by
          rw [Nat.add_assoc] at eqn
          have hz := gap_coeff_zero hf.1 ha.2.1 (S.add_mem (mul_mem hb.2.1 u) (mul_mem hc.2.1 v)) (he.trans eqn)
          have := Nat.find_min' hex ⟨v, by simpa [hz] using he.trans eqn⟩; omega,
        fun h1 => by
          obtain ⟨t, u, v, eqn⟩ := gen _ (hf.2 _ hb.2.1 hb.1)
          exact h1 ⟨t + 1, u, v, by simp only [Nat.succ_mul]; omega, Or.inl (by omega)⟩,
        fun h1 => by
          obtain ⟨t, u, v, eqn⟩ := gen _ (hf.2 _ hc.2.1 hc.1)
          exact h1 ⟨t + 1, u, v, by simp only [Nat.succ_mul]; omega, Or.inl (by omega)⟩⟩
      exact Finset.mem_image.2 ⟨(i, j), hT i j hcor, by dsimp [val]; omega⟩
    exact hpk.trans (Nat.mul_le_mul_right _ (by have := Finset.card_image_le (s := T) (f := val); omega))

end WilfProof

namespace SammartanoWilf

open AddSubmonoid WilfNumericalSemigroupConjecture

open scoped Classical

/-- The data used throughout: the multiplicity `m` and the conductor `c`. -/
structure Setup (S : AddSubmonoid ℕ) (m c : ℕ) : Prop where
  mpos : 0 < m
  mmem : m ∈ S
  mmin : ∀ x, 0 < x → x ∈ S → m ≤ x
  cpos : 0 < c
  cmem : ∀ y, c ≤ y → y ∈ S

variable {S : AddSubmonoid ℕ} {m c : ℕ}

lemma mul_mem' (hm : m ∈ S) (k : ℕ) : k * m ∈ S := by
  simpa [smul_eq_mul] using S.nsmul_mem hm k

lemma add_mul_mem' (hm : m ∈ S) {v : ℕ} (hv : v ∈ S) (k : ℕ) : v + k * m ∈ S :=
  S.add_mem hv (mul_mem' hm k)

/-- `w` lies in the Apéry set of `S` with respect to `m`. -/
def IsAp (S : AddSubmonoid ℕ) (m w : ℕ) : Prop := w ∈ S ∧ ¬ (m ≤ w ∧ w - m ∈ S)

lemma IsAp.lt (H : Setup S m c) {w : ℕ} (hw : IsAp S m w) : w < c + m := by
  by_contra h
  exact hw.2 ⟨by omega, H.cmem _ (by omega)⟩

lemma IsAp.gt (H : Setup S m c) {w : ℕ} (hw : IsAp S m w) (hw0 : w ≠ 0) : m < w := by
  have h := H.mmin w (Nat.pos_of_ne_zero hw0) hw.1
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact h
  · exact (hw.2 ⟨h.le, by rw [← h, Nat.sub_self]; exact S.zero_mem⟩).elim

lemma isAp_zero (H : Setup S m c) : IsAp S m 0 :=
  ⟨S.zero_mem, fun h => by have := h.1; have := H.mpos; omega⟩

lemma ap_false_of_lt (H : Setup S m c) {v w : ℕ} (hv : IsAp S m v) (hw : IsAp S m w)
    (hlt : v < w) (h : v % m = w % m) : False := by
  obtain ⟨k, hk⟩ : m ∣ w - v := (Nat.modEq_iff_dvd' hlt.le).1 h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : m * (j + 1) = j * m + m := by ring
  apply hw.2
  refine ⟨by omega, ?_⟩
  have e2 : w - m = v + j * m := by omega
  rw [e2]
  exact add_mul_mem' H.mmem hv.1 _

lemma ap_eq_of_mod_eq (H : Setup S m c) {v w : ℕ} (hv : IsAp S m v) (hw : IsAp S m w)
    (h : v % m = w % m) : v = w := by
  rcases lt_trichotomy v w with hlt | heq | hgt
  · exact (ap_false_of_lt H hv hw hlt h).elim
  · exact heq
  · exact (ap_false_of_lt H hw hv hgt h.symm).elim

lemma ap_exists (H : Setup S m c) {r : ℕ} (hr : r < m) : ∃ w, IsAp S m w ∧ w % m = r := by
  have hex : ∃ x, x ∈ S ∧ x % m = r := by
    refine ⟨r + c * m, H.cmem _ ?_, ?_⟩
    · have : c ≤ c * m := by nlinarith [H.mpos]
      omega
    · rw [Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt hr
  refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, ?_⟩, (Nat.find_spec hex).2⟩
  rintro ⟨hle, hmem⟩
  have hmod : (Nat.find hex - m) % m = r := by
    have e : Nat.find hex = (Nat.find hex - m) + m := by omega
    have h2 := (Nat.find_spec hex).2
    rw [e, Nat.add_mod_right] at h2
    exact h2
  have h3 := Nat.find_min' hex ⟨hmem, hmod⟩
  have := H.mpos
  omega

/-- The Apéry set, as a finset. -/
noncomputable def apSet (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  (Finset.range (c + m)).filter (IsAp S m)

lemma mem_apSet (H : Setup S m c) {w : ℕ} : w ∈ apSet S m c ↔ IsAp S m w := by
  unfold apSet
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.lt H, h⟩⟩

lemma card_apSet (H : Setup S m c) : (apSet S m c).card = m := by
  have himg : (apSet S m c).image (· % m) = Finset.range m := by
    ext r
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨w, -, rfl⟩
      exact Nat.mod_lt _ H.mpos
    · intro hr
      obtain ⟨w, hw, hwr⟩ := ap_exists H hr
      exact ⟨w, (mem_apSet H).2 hw, hwr⟩
  have hinj : Set.InjOn (· % m) (apSet S m c : Set ℕ) := by
    intro v hv w hw h
    exact ap_eq_of_mod_eq H ((mem_apSet H).1 (Finset.mem_coe.1 hv))
      ((mem_apSet H).1 (Finset.mem_coe.1 hw)) h
  calc (apSet S m c).card = ((apSet S m c).image (· % m)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = m := by rw [himg, Finset.card_range]

/-- The nonzero Apéry elements. -/
noncomputable def A0 (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ := (apSet S m c).erase 0

lemma mem_A0 (H : Setup S m c) {w : ℕ} : w ∈ A0 S m c ↔ IsAp S m w ∧ w ≠ 0 := by
  unfold A0
  rw [Finset.mem_erase, mem_apSet H]
  tauto

lemma card_A0 (H : Setup S m c) : (A0 S m c).card + 1 = m := by
  unfold A0
  rw [Finset.card_erase_of_mem ((mem_apSet H).2 (isAp_zero H)), card_apSet H]
  have := H.mpos
  omega

lemma A0_gt (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : m < w :=
  ((mem_A0 H).1 hw).1.gt H ((mem_A0 H).1 hw).2

lemma A0_lt (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : w < c + m :=
  ((mem_A0 H).1 hw).1.lt H

lemma A0_mem (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : w ∈ S :=
  ((mem_A0 H).1 hw).1.1

lemma A0_mod_ne_zero (H : Setup S m c) {w : ℕ} (hw : w ∈ A0 S m c) : w % m ≠ 0 := by
  intro h
  have := ap_eq_of_mod_eq H ((mem_A0 H).1 hw).1 (isAp_zero H) (by rw [h, Nat.zero_mod])
  exact ((mem_A0 H).1 hw).2 this

lemma A0_mod_inj (H : Setup S m c) {v w : ℕ} (hv : v ∈ A0 S m c) (hw : w ∈ A0 S m c)
    (h : v % m = w % m) : v = w :=
  ap_eq_of_mod_eq H ((mem_A0 H).1 hv).1 ((mem_A0 H).1 hw).1 h

/-- The minimal generators (atoms), exactly the set counted by `embeddingDim`. -/
def atomSet (S : AddSubmonoid ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ x ∈ S ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b}

noncomputable def Gf (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  (Finset.range (c + m)).filter (· ∈ atomSet S)

lemma atom_lt (H : Setup S m c) {x : ℕ} (hx : x ∈ atomSet S) : x < c + m := by
  simp only [atomSet, Set.mem_ofPred_eq] at hx
  by_contra h
  have := H.cpos
  exact hx.2.2 ⟨m, x - m, H.mpos, by omega, H.mmem, H.cmem _ (by omega), by omega⟩

lemma embeddingDim_eq (H : Setup S m c) : S.embeddingDim = (Gf S m c).card := by
  have hset : ((Gf S m c : Finset ℕ) : Set ℕ) = atomSet S := by
    ext x
    rw [Finset.mem_coe]
    unfold Gf
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨atom_lt H h, h⟩⟩
  show (atomSet S).ncard = _
  rw [← hset, Set.ncard_coe_finset]

lemma m_mem_Gf (H : Setup S m c) : m ∈ Gf S m c := by
  unfold Gf
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by have := H.cpos; omega, ?_⟩
  simp only [atomSet, Set.mem_ofPred_eq]
  refine ⟨H.mpos, H.mmem, ?_⟩
  rintro ⟨a, b, ha, hb, haS, hbS, hab⟩
  have := H.mmin a ha haS
  have := H.mmin b hb hbS
  omega

lemma Gf_erase_sub (H : Setup S m c) : (Gf S m c).erase m ⊆ A0 S m c := by
  intro x hx
  rw [Finset.mem_erase] at hx
  obtain ⟨hxm, hx⟩ := hx
  unfold Gf at hx
  rw [Finset.mem_filter] at hx
  have hat := hx.2
  simp only [atomSet, Set.mem_ofPred_eq] at hat
  obtain ⟨hx0, hxS, hxa⟩ := hat
  rw [mem_A0 H]
  refine ⟨⟨hxS, ?_⟩, by omega⟩
  rintro ⟨hle, hmem⟩
  exact hxa ⟨m, x - m, H.mpos, by omega, H.mmem, hmem, by omega⟩

/-- The nonzero Apéry elements that are not minimal generators. -/
noncomputable def NA (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  A0 S m c \ (Gf S m c).erase m

lemma NA_sub {x : ℕ} (hx : x ∈ NA S m c) : x ∈ A0 S m c := by
  unfold NA at hx
  exact (Finset.mem_sdiff.1 hx).1

lemma card_NA (H : Setup S m c) : (NA S m c).card + S.embeddingDim = m := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Gf_erase_sub H)
  have h2 := Finset.card_erase_of_mem (m_mem_Gf H)
  have h3 := card_A0 H
  have h4 : 1 ≤ (Gf S m c).card := Finset.card_pos.2 ⟨m, m_mem_Gf H⟩
  rw [embeddingDim_eq H]
  unfold NA
  omega

lemma NA_decomp (H : Setup S m c) {v : ℕ} (hv : v ∈ NA S m c) :
    ∃ a b, a ∈ A0 S m c ∧ b ∈ A0 S m c ∧ v = a + b := by
  have hvA := NA_sub hv
  unfold NA at hv
  have hvG := (Finset.mem_sdiff.1 hv).2
  have hvA' := (mem_A0 H).1 hvA
  have hvm : v ≠ m := by
    intro h
    rw [h] at hvA'
    exact hvA'.1.2 ⟨le_rfl, by rw [Nat.sub_self]; exact S.zero_mem⟩
  have hnot : v ∉ atomSet S := by
    intro hat
    apply hvG
    rw [Finset.mem_erase]
    refine ⟨hvm, ?_⟩
    unfold Gf
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hvA'.1.lt H, hat⟩
  simp only [atomSet, Set.mem_ofPred_eq, not_and, not_not] at hnot
  obtain ⟨a, b, ha, hb, haS, hbS, hab⟩ := hnot (Nat.pos_of_ne_zero hvA'.2) hvA'.1.1
  refine ⟨a, b, ?_, ?_, hab⟩
  · rw [mem_A0 H]
    refine ⟨⟨haS, ?_⟩, by omega⟩
    rintro ⟨hle, hmem⟩
    apply hvA'.1.2
    refine ⟨by omega, ?_⟩
    have := S.add_mem hmem hbS
    rwa [show a - m + b = v - m by omega] at this
  · rw [mem_A0 H]
    refine ⟨⟨hbS, ?_⟩, by omega⟩
    rintro ⟨hle, hmem⟩
    apply hvA'.1.2
    refine ⟨by omega, ?_⟩
    have := S.add_mem haS hmem
    rwa [show a + (b - m) = v - m by omega] at this

/-- Every non-generator nonzero Apéry element is a sum of two nonzero Apéry elements; so a set
`T` containing every such sum below `c + m` bounds the number of non-generators. -/
lemma card_NA_le (H : Setup S m c) (T : Finset ℕ)
    (hT : ∀ a b, a ∈ A0 S m c → b ∈ A0 S m c → a + b < c + m → a + b ∈ T) :
    (NA S m c).card ≤ T.card := by
  apply Finset.card_le_card
  intro v hv
  have hvA := NA_sub hv
  obtain ⟨a, b, ha, hb, rfl⟩ := NA_decomp H hv
  exact hT a b ha hb (A0_lt H hvA)

lemma exists_w12 (H : Setup S m c) (hm3 : 3 ≤ m) : ∃ w1 w2, w1 ∈ A0 S m c ∧ w2 ∈ A0 S m c ∧
    w1 < w2 ∧ (∀ x ∈ A0 S m c, w1 ≤ x) ∧ (∀ x ∈ A0 S m c, x ≠ w1 → w2 ≤ x) := by
  have hc := card_A0 H
  have hne : (A0 S m c).Nonempty := Finset.card_pos.1 (by omega)
  have hw1 : (A0 S m c).min' hne ∈ A0 S m c := Finset.min'_mem _ _
  have hne2 : ((A0 S m c).erase ((A0 S m c).min' hne)).Nonempty := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem hw1]
    omega
  have hw2 := Finset.min'_mem _ hne2
  rw [Finset.mem_erase] at hw2
  refine ⟨(A0 S m c).min' hne, ((A0 S m c).erase ((A0 S m c).min' hne)).min' hne2, hw1, hw2.2,
    ?_, fun x hx => Finset.min'_le _ _ hx,
    fun x hx hx1 => Finset.min'_le _ _ (Finset.mem_erase.2 ⟨hx1, hx⟩)⟩
  exact lt_of_le_of_ne (Finset.min'_le _ _ hw2.2) (Ne.symm hw2.1)

section W12

variable {w1 w2 : ℕ} (H : Setup S m c) (hw1 : w1 ∈ A0 S m c) (hw2 : w2 ∈ A0 S m c)
  (h1 : ∀ x ∈ A0 S m c, w1 ≤ x) (h2 : ∀ x ∈ A0 S m c, x ≠ w1 → w2 ≤ x)
include H hw1 hw2 h1 h2

/-- Sammartano, Lemma 14 (in the form `w1 + w2 < c + m`). -/
lemma lemma14 (he : S.embeddingDim + 2 ≤ m) : w1 + w2 < c + m := by
  by_contra hcon
  have hc1 := card_NA_le H {w1 + w1} (fun a b ha hb hab => by
    rw [Finset.mem_singleton]
    by_cases ha1 : a = w1
    · by_cases hb1 : b = w1
      · rw [ha1, hb1]
      · have := h2 b hb hb1
        have := h1 a ha
        omega
    · have := h2 a ha ha1
      have := h1 b hb
      omega)
  rw [Finset.card_singleton] at hc1
  have := card_NA H
  omega

/-- Sammartano, Lemma 16 (in the form `w2 < c`). -/
lemma lemma16 (he : S.embeddingDim + 3 ≤ m) : w2 < c := by
  by_contra hcon
  have hc1 := card_NA_le H {w1 + w1} (fun a b ha hb hab => by
    rw [Finset.mem_singleton]
    by_cases ha1 : a = w1
    · by_cases hb1 : b = w1
      · rw [ha1, hb1]
      · have := h2 b hb hb1
        have := A0_gt H ha
        omega
    · have := h2 a ha ha1
      have := A0_gt H hb
      omega)
  rw [Finset.card_singleton] at hc1
  have := card_NA H
  omega

/-- The core of Sammartano, Lemma 17: if every nonzero Apéry element other than `w1, w2` is at
least `c`, then `m - e ≤ 3`. -/
lemma lemma17 (hall : ∀ x ∈ A0 S m c, x ≠ w1 → x ≠ w2 → c ≤ x) :
    m ≤ S.embeddingDim + 3 := by
  have hc1 := card_NA_le H {w1 + w1, w1 + w2, w2 + w2} (fun a b ha hb hab => by
    have hA : a = w1 ∨ a = w2 := by
      by_contra hn
      push Not at hn
      have := hall a ha hn.1 hn.2
      have := A0_gt H hb
      omega
    have hB : b = w1 ∨ b = w2 := by
      by_contra hn
      push Not at hn
      have := hall b hb hn.1 hn.2
      have := A0_gt H ha
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rw [hA, hB]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (Nat.add_comm _ _))
    · exact Or.inr (Or.inr rfl))
  have h3 : ({w1 + w1, w1 + w2, w2 + w2} : Finset ℕ).card ≤ 3 := Finset.card_le_three
  have := card_NA H
  omega

end W12

/-- The non-maximal nonzero Apéry elements. -/
noncomputable def NM (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  (A0 S m c).filter (fun x => ∃ y ∈ A0 S m c, x + y ∈ A0 S m c)

lemma mem_NM {a b : ℕ} (ha : a ∈ A0 S m c) (hb : b ∈ A0 S m c) (hab : a + b ∈ A0 S m c) :
    a ∈ NM S m c := by
  unfold NM
  rw [Finset.mem_filter]
  exact ⟨ha, b, hb, hab⟩

/-- Sammartano, Lemma 6, through the type bound `c ≤ (t + 1) n` of Fröberg, Gottlieb and
Häggkvist (`WilfProof.count_peaks`): if `m ≤ e + 2` then Wilf's inequality holds. -/
lemma small_gap (H : Setup S m S.conductor) (hS : S.IsNumericalSemigroup)
    (he : m ≤ S.embeddingDim + 2) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  set c := S.conductor with hc
  let P := (Finset.range c).filter (WilfProof.peak S)
  have hP : ∀ f, WilfProof.peak S f → f ∈ P := by
    intro f hf
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hf⟩
    by_contra h
    exact hf.1 (H.cmem _ (by omega))
  have hcount := WilfProof.count_peaks hS P hP
  have himg : P.image (· + m) ⊆ A0 S m c \ NM S m c := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    rw [Finset.mem_filter] at hf
    have hpk := hf.2
    have hfm : f + m ∈ A0 S m c := by
      rw [mem_A0 H]
      refine ⟨⟨hpk.2 m H.mmem H.mpos, ?_⟩, by have := H.mpos; omega⟩
      rintro ⟨-, h⟩
      rw [Nat.add_sub_cancel] at h
      exact hpk.1 h
    rw [Finset.mem_sdiff]
    refine ⟨hfm, ?_⟩
    unfold NM
    rw [Finset.mem_filter]
    rintro ⟨-, y, hy, hy2⟩
    have hy' := (mem_A0 H).1 hy
    have hy2' := (mem_A0 H).1 hy2
    apply hy2'.1.2
    refine ⟨by omega, ?_⟩
    have := hpk.2 y hy'.1.1 (Nat.pos_of_ne_zero hy'.2)
    rwa [show f + m + y - m = f + y by omega]
  have hcardP : P.card ≤ (A0 S m c \ NM S m c).card := by
    have := Finset.card_le_card himg
    rwa [Finset.card_image_of_injective _ (add_left_injective m)] at this
  have hNMsub : NM S m c ⊆ A0 S m c := Finset.filter_subset _ _
  have hsd := Finset.card_sdiff_add_card_eq_card hNMsub
  have hA := card_A0 H
  have hNA := card_NA H
  have hNM : m ≤ S.embeddingDim + (NM S m c).card := by
    rcases Nat.lt_or_ge S.embeddingDim m with hlt | hge
    · obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < (NA S m c).card by omega)
      have hvA := NA_sub hv
      obtain ⟨a, b, ha, hb, rfl⟩ := NA_decomp H hv
      have haNM : a ∈ NM S m c := mem_NM ha hb hvA
      by_cases h1 : S.embeddingDim + 1 = m
      · have := Finset.card_pos.2 ⟨a, haNM⟩
        omega
      · have h2 : 1 < (NA S m c).card := by omega
        obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.1 h2
        have huA := NA_sub hu
        have hwA := NA_sub hw
        obtain ⟨a1, b1, ha1, hb1, rfl⟩ := NA_decomp H hu
        obtain ⟨a2, b2, ha2, hb2, rfl⟩ := NA_decomp H hw
        by_contra hlt2
        have hle1 : (NM S m c).card ≤ 1 := by omega
        rw [Finset.card_le_one] at hle1
        have m1 := mem_NM ha1 hb1 huA
        have m2 := mem_NM hb1 ha1 (by rwa [Nat.add_comm] at huA)
        have m3 := mem_NM ha2 hb2 hwA
        have m4 := mem_NM hb2 ha2 (by rwa [Nat.add_comm] at hwA)
        have e1 := hle1 _ m1 _ m2
        have e2 := hle1 _ m1 _ m3
        have e3 := hle1 _ m1 _ m4
        exact huw (by omega)
    · omega
  calc c ≤ (P.card + 1) * sporadicCount S := hcount
    _ ≤ S.embeddingDim * sporadicCount S := Nat.mul_le_mul_right _ (by omega)

lemma arith_main (c m e n L : ℕ) (hc : c ≤ L * m + m) (hme : m ≤ 2 * e) (hn : 2 * L + 2 ≤ n) :
    c ≤ e * n := by
  have h1 : (L + 1) * m ≤ (L + 1) * (2 * e) := Nat.mul_le_mul_left _ hme
  have h2 : e * (2 * L + 2) ≤ e * n := Nat.mul_le_mul_left _ hn
  nlinarith

lemma arith_last (c m e n L : ℕ) (hm : m = e + 3) (hm7 : 7 ≤ m) (hL : 1 ≤ L)
    (hc : c + 2 ≤ L * m + m) (hn : 2 * L + 1 ≤ n) : c ≤ e * n := by
  subst hm
  have h1 : e * (2 * L + 1) ≤ e * n := Nat.mul_le_mul_left _ hn
  have h2 : 4 * L ≤ e * L := Nat.mul_le_mul_right _ (by omega)
  nlinarith

lemma three_le_card {s : Finset ℕ} {x y z : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ s.card := by
  have hsub : ({x, y, z} : Finset ℕ) ⊆ s := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have h3 : ({x, y, z} : Finset ℕ).card = 3 := Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have := Finset.card_le_card hsub
  omega

/-- Sammartano, Theorem 18, in the case `m ≥ e + 3`. -/
lemma large_gap (H : Setup S m S.conductor) (hS : S.IsNumericalSemigroup)
    (h3 : 3 * m < S.conductor) (h2e : m ≤ 2 * S.embeddingDim) (he3 : S.embeddingDim + 3 ≤ m) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  set c := S.conductor with hc
  set e := S.embeddingDim with he
  obtain ⟨w1, w2, hw1, hw2, hw12, h1, h2⟩ := exists_w12 H (by omega)
  have hw2c : w2 < c := lemma16 H hw1 hw2 h1 h2 he3
  have h14 : w1 + w2 < c + m := lemma14 H hw1 hw2 h1 h2 (by omega)
  -- the last interval
  set L := (c - 1) / m with hL
  have hLm : L * m ≤ c - 1 := Nat.div_mul_le_self _ _
  have hcL : c - 1 < L * m + m := Nat.lt_div_mul_add H.mpos
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0, Nat.zero_mul] at hcL
      omega
    · exact h0
  -- residues and quotients of `w1, w2`
  set a := w1 / m with ha
  set r1 := w1 % m with hr1
  set b := w2 / m with hb
  set r2 := w2 % m with hr2
  have hw1d : a * m + r1 = w1 := Nat.div_add_mod' w1 m
  have hw2d : b * m + r2 = w2 := Nat.div_add_mod' w2 m
  have hr1m : r1 < m := Nat.mod_lt _ H.mpos
  have hr2m : r2 < m := Nat.mod_lt _ H.mpos
  have hr10 : r1 ≠ 0 := A0_mod_ne_zero H hw1
  have hr20 : r2 ≠ 0 := A0_mod_ne_zero H hw2
  have hr12 : r1 ≠ r2 := fun h => (Nat.ne_of_lt hw12) (A0_mod_inj H hw1 hw2 h)
  have hab : a ≤ b := Nat.div_le_div_right hw12.le
  have hbL : b ≤ L := by
    by_contra hcon
    have : (L + 1) * m ≤ b * m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have habL : a + b ≤ L + 1 := by
    by_contra hcon
    have : (L + 2) * m ≤ (a + b) * m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.add_mul] at this
    omega
  have haL : a ≤ L := by omega
  -- elements of the class of `w1` and `w2`
  have hmemj1 : ∀ j, w1 + j * m ∈ S := fun j => add_mul_mem' H.mmem (A0_mem H hw1) j
  have hmemj2 : ∀ j, w2 + j * m ∈ S := fun j => add_mul_mem' H.mmem (A0_mem H hw2) j
  have hLa : (L - a) * m + a * m = L * m := by rw [← Nat.add_mul, Nat.sub_add_cancel haL]
  have hLb : (L - b) * m + b * m = L * m := by rw [← Nat.add_mul, Nat.sub_add_cancel hbL]
  have hLr1 : L * m + r1 ∈ S := by
    have := hmemj1 (L - a)
    rwa [show w1 + (L - a) * m = L * m + r1 by omega] at this
  have hLr2 : L * m + r2 ∈ S := by
    have := hmemj2 (L - b)
    rwa [show w2 + (L - b) * m = L * m + r2 by omega] at this
  -- the elements below `L * m`
  let F0 := (Finset.range L).image (fun k => k * m)
  let F1 := (Finset.range (L - a)).image (fun j => w1 + j * m)
  let F2 := (Finset.range (L - b)).image (fun j => w2 + j * m)
  have mod0 : ∀ x ∈ F0, x % m = 0 := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact Nat.mul_mod_left k m
  have mod1 : ∀ x ∈ F1, x % m = r1 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact Nat.add_mul_mod_self_right w1 j m
  have mod2 : ∀ x ∈ F2, x % m = r2 := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact Nat.add_mul_mod_self_right w2 j m
  have cF0 : F0.card = L :=
    (Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_right H.mpos h)).trans
      (Finset.card_range L)
  have cF1 : F1.card = L - a :=
    (Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_right H.mpos
      (Nat.add_left_cancel h))).trans (Finset.card_range _)
  have cF2 : F2.card = L - b :=
    (Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_right H.mpos
      (Nat.add_left_cancel h))).trans (Finset.card_range _)
  have d12 : Disjoint F1 F2 := Finset.disjoint_left.2 fun x hx1 hx2 => by
    have := mod1 x hx1
    have := mod2 x hx2
    omega
  have d0 : Disjoint F0 (F1 ∪ F2) := Finset.disjoint_left.2 fun x hx0 hx12 => by
    have := mod0 x hx0
    rcases Finset.mem_union.1 hx12 with h | h
    · have := mod1 x h
      omega
    · have := mod2 x h
      omega
  let F := F0 ∪ (F1 ∪ F2)
  have cF' : F.card = F0.card + (F1.card + F2.card) :=
    (Finset.card_union_of_disjoint d0).trans (congrArg _ (Finset.card_union_of_disjoint d12))
  have cF : F.card + a + b = 3 * L := by
    rw [cF', cF0, cF1, cF2]
    omega
  let Flow := (Finset.range (L * m)).filter (· ∈ S)
  have memFlow : ∀ x, x ∈ Flow ↔ x ∈ Finset.range (L * m) ∧ x ∈ S := fun x => Finset.mem_filter
  have hFsub : F ⊆ Flow := by
    intro x hx
    rw [memFlow, Finset.mem_range]
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.mem_range] at hk
      have : (k + 1) * m ≤ L * m := Nat.mul_le_mul_right _ hk
      rw [Nat.add_mul, Nat.one_mul] at this
      exact ⟨by have := H.mpos; omega, mul_mem' H.mmem k⟩
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        rw [Finset.mem_range] at hj
        have : (a + j + 1) * m ≤ L * m := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
        exact ⟨by omega, hmemj1 j⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        rw [Finset.mem_range] at hj
        have : (b + j + 1) * m ≤ L * m := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
        exact ⟨by omega, hmemj2 j⟩
  -- the elements in the last interval
  let T := (Finset.Ico (L * m) c).filter (· ∈ S)
  have memT : ∀ x, x ∈ T ↔ x ∈ Finset.Ico (L * m) c ∧ x ∈ S := fun x => Finset.mem_filter
  have hLmT : L * m ∈ T := by
    rw [memT, Finset.mem_Ico]
    exact ⟨⟨le_rfl, by omega⟩, mul_mem' H.mmem L⟩
  have hT1 : 1 ≤ T.card := Finset.card_pos.2 ⟨_, hLmT⟩
  have hdisj : Disjoint Flow T := Finset.disjoint_left.2 fun x hx1 hx2 => by
    rw [memFlow, Finset.mem_range] at hx1
    rw [memT, Finset.mem_Ico] at hx2
    omega
  have hn : Flow.card + T.card ≤ sporadicCount S := by
    rw [← Finset.card_union_of_disjoint hdisj]
    unfold sporadicCount
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range]
    rcases Finset.mem_union.1 hx with h | h
    · rw [memFlow, Finset.mem_range] at h
      exact ⟨by omega, h.2⟩
    · rw [memT, Finset.mem_Ico] at h
      exact ⟨h.1.2, h.2⟩
  have hlow : F.card ≤ Flow.card := Finset.card_le_card hFsub
  -- the case analysis of Sammartano's Theorem 18
  rcases Nat.lt_or_ge (a + b) (L + 1) with habL' | habL'
  · -- `a + b ≤ L`
    rcases Nat.lt_or_ge 1 T.card with hT2 | hT2
    · exact arith_main c m e (sporadicCount S) L (by omega) h2e (by omega)
    · have hT : T.card = 1 := by omega
      have hcr : ∀ r, r ≠ 0 → L * m + r ∈ S → c ≤ L * m + r := by
        intro r hr0 hrS
        by_contra hcon
        have hmemT : L * m + r ∈ T := by
          rw [memT, Finset.mem_Ico]
          exact ⟨⟨by omega, by omega⟩, hrS⟩
        have := Finset.card_le_one.1 (by omega) _ hmemT _ hLmT
        omega
      have hc1 := hcr r1 hr10 hLr1
      have hc2 := hcr r2 hr20 hLr2
      by_cases hextra : ∃ v ∈ A0 S m c, v ≠ w1 ∧ v ≠ w2 ∧ v < L * m
      · obtain ⟨v, hv, hv1, hv2, hvL⟩ := hextra
        have hvF : v ∉ F := by
          intro hvF
          rcases Finset.mem_union.1 hvF with h | h
          · exact A0_mod_ne_zero H hv (mod0 v h)
          · rcases Finset.mem_union.1 h with h | h
            · exact hv1 (A0_mod_inj H hv hw1 (mod1 v h))
            · exact hv2 (A0_mod_inj H hv hw2 (mod2 v h))
        have hsub : insert v F ⊆ Flow := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | h
          · rw [memFlow, Finset.mem_range]
            exact ⟨hvL, A0_mem H hv⟩
          · exact hFsub h
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hvF] at this
        exact arith_main c m e (sporadicCount S) L (by omega) h2e (by omega)
      · push Not at hextra
        have hall : ∀ x ∈ A0 S m c, x ≠ w1 → x ≠ w2 → c ≤ x := by
          intro x hx hx1 hx2
          have hxL := hextra x hx hx1 hx2
          by_contra hcon
          have hxT : x ∈ T := by
            rw [memT, Finset.mem_Ico]
            exact ⟨⟨hxL, by omega⟩, A0_mem H hx⟩
          have hxe := Finset.card_le_one.1 (by omega) _ hxT _ hLmT
          apply A0_mod_ne_zero H hx
          rw [hxe]
          exact Nat.mul_mod_left L m
        have h17 := lemma17 H hw1 hw2 h1 h2 hall
        rcases Nat.lt_or_ge m 7 with hm7 | hm7
        · exact WilfProof.main hS (by omega)
        · exact arith_last c m e (sporadicCount S) L (by omega) hm7 hL1 (by omega) (by omega)
  · -- `a + b = L + 1`: Sammartano's Lemma 15 gives three elements in the last interval
    have habm : a * m + b * m = L * m + m := by
      rw [← Nat.add_mul, show a + b = L + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hr1c : L * m + r1 < c := by omega
    have hr2c : L * m + r2 < c := by omega
    have hT3 : 3 ≤ T.card := by
      refine three_le_card (y := L * m + r1) (z := L * m + r2) hLmT ?_ ?_ (by omega) (by omega)
        (by omega)
      · rw [memT, Finset.mem_Ico]
        exact ⟨⟨by omega, hr1c⟩, hLr1⟩
      · rw [memT, Finset.mem_Ico]
        exact ⟨⟨by omega, hr2c⟩, hLr2⟩
    exact arith_main c m e (sporadicCount S) L (by omega) h2e (by omega)

/-- Sammartano (2012), Theorem 18, restricted to `3 m < c`. -/
theorem sammartano (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (h3 : 3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor)
    (h2 : sInf {x : ℕ | 0 < x ∧ x ∈ S} ≤ 2 * S.embeddingDim) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  set m := sInf {x : ℕ | 0 < x ∧ x ∈ S} with hm
  have hcpos : 0 < S.conductor := by omega
  have hcmem : ∀ y, S.conductor ≤ y → y ∈ S := fun y hy => hS.mem_of_conductor_le hy
  have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := ⟨S.conductor, hcpos, hcmem _ le_rfl⟩
  obtain ⟨hmpos, hmS⟩ : 0 < m ∧ m ∈ S := Nat.sInf_mem hne
  have H : Setup S m S.conductor :=
    ⟨hmpos, hmS, fun x hx hxS => Nat.sInf_le ⟨hx, hxS⟩, hcpos, hcmem⟩
  rcases Nat.lt_or_ge (S.embeddingDim + 2) m with hlt | hge
  · exact large_gap H hS h3 h2 (by omega)
  · exact small_gap H hS hge

end SammartanoWilf


namespace EliahouWilf

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- An Apéry element is at most every element of `S` in its class. -/
lemma ap_le_of_mem (H : Setup S m c) {v w : ℕ} (hv : v ∈ S) (hw : IsAp S m w)
    (h : v % m = w % m) : w ≤ v := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ : m ∣ w - v := (Nat.modEq_iff_dvd' hlt.le).1 h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero] at hk
      omega
    · exact h0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : m * (j + 1) = j * m + m := by ring
  apply hw.2
  refine ⟨by omega, ?_⟩
  have e2 : w - m = v + j * m := by omega
  rw [e2]
  exact add_mul_mem' H.mmem hv _

/-- The depth `δ(x)`: for `x < c + m`, the unique `d` with `x + d m ∈ [c, c + m)`. -/
def dep (m c x : ℕ) : ℕ := (c + m - 1 - x) / m

/-- The depth `q = ⌈c / m⌉` of the semigroup. -/
def qq (m c : ℕ) : ℕ := (c + m - 1) / m

lemma dep_zero : dep m c 0 = qq m c := by simp [dep, qq]

lemma dep_upper (x : ℕ) : dep m c x * m ≤ c + m - 1 - x := Nat.div_mul_le_self _ _

lemma dep_lower (hm : 0 < m) (x : ℕ) : c + m - 1 - x < dep m c x * m + m :=
  Nat.lt_div_mul_add hm

lemma qq_upper : qq m c * m ≤ c + m - 1 := Nat.div_mul_le_self _ _

lemma qq_lower (hm : 0 < m) : c + m - 1 < qq m c * m + m := Nat.lt_div_mul_add hm

lemma dep_spec (hm : 0 < m) {x : ℕ} (hx : x < c + m) :
    c ≤ x + dep m c x * m ∧ x + dep m c x * m < c + m := by
  have h1 := dep_upper (m := m) (c := c) x
  have h2 := dep_lower (c := c) hm x
  constructor <;> omega

/-- For `x < c + m`: `x + j m < c` iff `j < δ(x)`. -/
lemma lt_c_iff (hm : 0 < m) {x j : ℕ} (hx : x < c + m) : x + j * m < c ↔ j < dep m c x := by
  have h1 := dep_upper (m := m) (c := c) x
  have h2 := dep_lower (c := c) hm x
  constructor
  · intro h
    by_contra hj
    push Not at hj
    have : dep m c x * m ≤ j * m := Nat.mul_le_mul_right _ hj
    omega
  · intro hj
    have : (j + 1) * m ≤ dep m c x * m := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- Eliahou, Proposition 2.9: `|L| = Σ_{w ∈ Ap} δ(w)`, i.e. `q + τ(X)`. -/
lemma card_L (H : Setup S m S.conductor) :
    sporadicCount S = ∑ w ∈ apSet S m S.conductor, dep m S.conductor w := by
  set c := S.conductor with hc
  have hm := H.mpos
  let F : ℕ → Finset ℕ := fun w => (Finset.range (dep m c w)).image (fun j => w + j * m)
  have hcard : sporadicCount S = ((apSet S m c).biUnion F).card := by
    unfold sporadicCount
    congr 1
    ext x
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    constructor
    · rintro ⟨hxc, hxS⟩
      obtain ⟨w, hw, hwr⟩ := ap_exists H (Nat.mod_lt x hm)
      have hwx : w ≤ x := ap_le_of_mem H hxS hw hwr.symm
      obtain ⟨j, hj⟩ : m ∣ x - w := (Nat.modEq_iff_dvd' hwx).1 hwr
      have hxe : x = w + j * m := by rw [Nat.mul_comm] at hj; omega
      refine ⟨w, (mem_apSet H).2 hw, ?_⟩
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_range.2 ((lt_c_iff hm (hw.lt H)).1 (hxe ▸ hxc)), hxe.symm⟩
    · rintro ⟨w, hw, hx⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have hw' := (mem_apSet H).1 hw
      exact ⟨(lt_c_iff hm (hw'.lt H)).2 (Finset.mem_range.1 hj), add_mul_mem' H.mmem hw'.1 j⟩
  rw [hcard, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro w _
    exact (Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_right hm
      (Nat.add_left_cancel h))).trans (Finset.card_range _)
  · intro a ha b hb hab
    try rw [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxa
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hxb
    apply hab
    apply ap_eq_of_mod_eq H ((mem_apSet H).1 ha) ((mem_apSet H).1 hb)
    have h1 := Nat.add_mul_mod_self_right a i m
    have h2 := Nat.add_mul_mod_self_right b j m
    rw [hj] at h2
    omega

/-- Eliahou, (7): for an edge `x + y ∈ X`, `δ(x) + δ(y) + 1 ≥ q + δ(x + y)`, and without the `+ 1`
when `c = q m`. -/
lemma edge_ineq (hm : 0 < m) {x y : ℕ} (hxy : x + y < c + m) (hcx : c ≤ x + dep m c x * m)
    (hcy : c ≤ y + dep m c y * m) :
    qq m c + dep m c (x + y) ≤ dep m c x + dep m c y + 1 ∧
      (qq m c * m = c → qq m c + dep m c (x + y) ≤ dep m c x + dep m c y) := by
  have h3 := dep_upper (m := m) (c := c) (x + y)
  have hq1 := qq_upper (m := m) (c := c)
  have hq2 := qq_lower (c := c) hm
  have key : c + dep m c (x + y) * m + 1 ≤ dep m c x * m + dep m c y * m + m := by omega
  constructor
  · have h : (qq m c + dep m c (x + y)) * m < (dep m c x + dep m c y + 2) * m := by
      simp only [Nat.add_mul]
      omega
    have := Nat.lt_of_mul_lt_mul_right h
    omega
  · intro hc
    have h : (qq m c + dep m c (x + y)) * m < (dep m c x + dep m c y + 1) * m := by
      simp only [Nat.add_mul]
      omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h)

end EliahouWilf


namespace EliahouH2

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- `ρ = q m − c`, so that `c = q m − ρ`. -/
def rho (m c : ℕ) : ℕ := qq m c * m - c

lemma c_le_qm (hm : 0 < m) : c ≤ qq m c * m := by
  have := qq_lower (c := c) hm
  omega

lemma rho_lt (hm : 0 < m) : rho m c < m := by
  unfold rho
  have := qq_upper (m := m) (c := c)
  omega

lemma A0_dep_spec (H : Setup S m c) {x : ℕ} (hx : x ∈ A0 S m c) :
    c ≤ x + dep m c x * m ∧ x + dep m c x * m < c + m :=
  dep_spec H.mpos (A0_lt H hx)

/-- A summand of an element of `X` lies below the conductor. -/
lemma vertex_lt (H : Setup S m c) {x y : ℕ} (hy : y ∈ A0 S m c) (hxy : x + y ∈ A0 S m c) :
    x < c := by
  have h1 := A0_lt H hxy
  have h2 := A0_gt H hy
  omega

lemma one_le_dep (hm : 0 < m) {x : ℕ} (hx : x < c) : 1 ≤ dep m c x := by
  have h := (lt_c_iff (c := c) hm (x := x) (j := 0) (by omega)).1 (by simpa using hx)
  omega

/-- Eliahou, Lemma 28: an edge `x + y ∈ X` has `q ≤ δ x + δ y + 1`. -/
lemma edge_bound (H : Setup S m c) {x y : ℕ} (hx : x ∈ A0 S m c) (hy : y ∈ A0 S m c)
    (hxy : x + y ∈ A0 S m c) : qq m c ≤ dep m c x + dep m c y + 1 := by
  have := (edge_ineq H.mpos (A0_lt H hxy) (A0_dep_spec H hx).1 (A0_dep_spec H hy).1).1
  omega

/-- A weak edge (`δ x + δ y + 1 = q`) has its weight in the window `[c + m − ρ, c + m)`. -/
lemma weak_window (H : Setup S m c) {x y : ℕ} (hx : x ∈ A0 S m c) (hy : y ∈ A0 S m c)
    (hw : dep m c x + dep m c y + 1 = qq m c) : c + m - rho m c ≤ x + y := by
  have h1 := (A0_dep_spec H hx).1
  have h2 := (A0_dep_spec H hy).1
  have hq := c_le_qm (c := c) H.mpos
  have e1 : dep m c x * m + dep m c y * m + m = qq m c * m := by
    rw [← hw, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  unfold rho
  omega

/-- Eliahou, Proposition 33: at most `ρ` elements of `X` lie in the window `[c + m − ρ, c + m)`. -/
lemma card_window_le (H : Setup S m c) (T : Finset ℕ) (hT : T ⊆ A0 S m c)
    (hw : ∀ z ∈ T, c + m - rho m c ≤ z) : T.card ≤ rho m c := by
  calc T.card ≤ (Finset.range (rho m c)).card := by
        apply Finset.card_le_card_of_injOn (fun z => z - (c + m - rho m c))
        · intro z hz
          rw [Finset.mem_coe] at hz
          rw [Finset.mem_coe, Finset.mem_range]
          show z - (c + m - rho m c) < rho m c
          have := A0_lt H (hT hz)
          have := hw z hz
          have := rho_lt (c := c) H.mpos
          omega
        · intro a ha b hb hab
          rw [Finset.mem_coe] at ha hb
          have := hw a ha
          have := hw b hb
          simp only at hab
          have := rho_lt (c := c) H.mpos
          omega
    _ = rho m c := Finset.card_range _

lemma sporadic_eq (H : Setup S m S.conductor) :
    sporadicCount S = qq m S.conductor + ∑ x ∈ A0 S m S.conductor, dep m S.conductor x := by
  rw [card_L H]
  have h0 : (0 : ℕ) ∈ apSet S m S.conductor := (mem_apSet H).2 (isAp_zero H)
  rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase _ _), dep_zero]
  rfl

/-- Wilf's inequality follows from `q |X ∩ D| ≤ e τ(X) + ρ`. -/
lemma wilf_of_W (H : Setup S m S.conductor)
    (hW : qq m S.conductor * (NA S m S.conductor).card ≤
      S.embeddingDim * (∑ x ∈ A0 S m S.conductor, dep m S.conductor x) + rho m S.conductor) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  rw [sporadic_eq H]
  have hNA := card_NA H
  have hq := c_le_qm (c := S.conductor) H.mpos
  unfold rho at hW
  have h1 : qq m S.conductor * m = qq m S.conductor * (NA S m S.conductor).card +
      qq m S.conductor * S.embeddingDim := by
    rw [← Nat.mul_add, hNA]
  have h2 : S.embeddingDim * (qq m S.conductor + ∑ x ∈ A0 S m S.conductor, dep m S.conductor x)
      = S.embeddingDim * qq m S.conductor +
        S.embeddingDim * ∑ x ∈ A0 S m S.conductor, dep m S.conductor x := Nat.mul_add _ _ _
  have h3 : S.embeddingDim * qq m S.conductor = qq m S.conductor * S.embeddingDim :=
    Nat.mul_comm _ _
  omega

/-- The total depth `τ(X)` bounds `Σ_U δ + (|W| − |U|)` for `U ⊆ W ⊆ X` with positive depths on `W`. -/
lemma tau_ge (U W : Finset ℕ) (hUW : U ⊆ W) (hW : W ⊆ A0 S m c)
    (hpos : ∀ w ∈ W, 1 ≤ dep m c w) :
    ∑ v ∈ U, dep m c v + (W.card - U.card) ≤ ∑ x ∈ A0 S m c, dep m c x := by
  have h1 : ∑ x ∈ W, dep m c x ≤ ∑ x ∈ A0 S m c, dep m c x :=
    Finset.sum_le_sum_of_subset hW
  have h2 : ∑ x ∈ W, dep m c x = ∑ x ∈ W \ U, dep m c x + ∑ v ∈ U, dep m c v :=
    (Finset.sum_sdiff hUW).symm
  have h3 : (W \ U).card ≤ ∑ x ∈ W \ U, dep m c x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun x hx => hpos x (Finset.mem_sdiff.1 hx).1)
  have h4 := Finset.card_sdiff_add_card_eq_card hUW
  omega

end EliahouH2

namespace EliahouH2

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- Eliahou, Lemma 13: a nonzero summand of an element of `X` lies in `X`. -/
lemma summand_mem (H : Setup S m c) {a b : ℕ} (ha : a ∈ S) (ha0 : a ≠ 0) (hb : b ∈ S)
    (hab : a + b ∈ A0 S m c) : a ∈ A0 S m c := by
  have h := (mem_A0 H).1 hab
  rw [mem_A0 H]
  refine ⟨⟨ha, ?_⟩, ha0⟩
  rintro ⟨hle, hmem⟩
  apply h.1.2
  refine ⟨by omega, ?_⟩
  have := S.add_mem hmem hb
  rwa [show a - m + b = a + b - m by omega] at this

lemma A0_ne_zero (H : Setup S m c) {a : ℕ} (ha : a ∈ A0 S m c) : a ≠ 0 := by
  have := A0_gt H ha
  omega

/-- If `a + b ∈ X` with `a, b ∈ X` then both are in `X` (left summand). -/
lemma sum_left (H : Setup S m c) {a b : ℕ} (ha : a ∈ A0 S m c) (hb : b ∈ A0 S m c)
    (hab : a + b ∈ A0 S m c) : a ∈ A0 S m c := ha

/-- A subsum of a three-term element of `X` lies in `X`. -/
lemma sum3 (H : Setup S m c) {a b d : ℕ} (ha : a ∈ A0 S m c) (hb : b ∈ A0 S m c)
    (hd : d ∈ A0 S m c) (habd : a + b + d ∈ A0 S m c) : a + b ∈ A0 S m c :=
  summand_mem H (S.add_mem (A0_mem H ha) (A0_mem H hb)) (by have := A0_gt H ha; omega)
    (A0_mem H hd) habd

/-- `X ∩ D`: the elements of `X` that are sums of two elements of `X`. -/
lemma mem_NA_iff (H : Setup S m c) {v : ℕ} :
    v ∈ NA S m c ↔ v ∈ A0 S m c ∧ ∃ a ∈ A0 S m c, ∃ b ∈ A0 S m c, v = a + b := by
  constructor
  · intro hv
    obtain ⟨a, b, ha, hb, rfl⟩ := NA_decomp H hv
    exact ⟨NA_sub hv, a, ha, b, hb, rfl⟩
  · rintro ⟨hv, a, ha, b, hb, rfl⟩
    unfold NA
    rw [Finset.mem_sdiff]
    refine ⟨hv, ?_⟩
    intro hG
    rw [Finset.mem_erase] at hG
    unfold Gf at hG
    rw [Finset.mem_filter] at hG
    have hat := hG.2.2
    simp only [atomSet, Set.mem_ofPred_eq] at hat
    exact hat.2.2 ⟨a, b, by have := A0_gt H ha; omega, by have := A0_gt H hb; omega,
      A0_mem H ha, A0_mem H hb, rfl⟩

/-- Eliahou, Lemma 43: `e ≥ |T| + 1` for a set `T` of primitive elements of `X`. -/
lemma e_ge (H : Setup S m c) (T : Finset ℕ) (hT : ∀ x ∈ T, x ∈ A0 S m c ∧ x ∉ NA S m c) :
    T.card + 1 ≤ S.embeddingDim := by
  rw [embeddingDim_eq H]
  have hsub : insert m T ⊆ Gf S m c := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact m_mem_Gf H
    · obtain ⟨hxA, hxN⟩ := hT x hx
      unfold NA at hxN
      rw [Finset.mem_sdiff, not_and, not_not] at hxN
      exact Finset.mem_of_mem_erase (hxN hxA)
  have hm : m ∉ T := fun h => by have := A0_gt H (hT m h).1; omega
  calc T.card + 1 = (insert m T).card := (Finset.card_insert_of_notMem hm).symm
    _ ≤ (Gf S m c).card := Finset.card_le_card hsub

/-- The vertex set of `G(S)`: elements of `X` with a neighbour. -/
noncomputable def Vx (S : AddSubmonoid ℕ) (m c : ℕ) : Finset ℕ :=
  (A0 S m c).filter (fun x => ∃ y ∈ A0 S m c, x + y ∈ A0 S m c)

lemma mem_Vx {v : ℕ} : v ∈ Vx S m c ↔ v ∈ A0 S m c ∧ ∃ y ∈ A0 S m c, v + y ∈ A0 S m c := by
  unfold Vx
  rw [Finset.mem_filter]

lemma Vx_sub : Vx S m c ⊆ A0 S m c := Finset.filter_subset _ _

lemma Vx_dep (H : Setup S m c) {v : ℕ} (hv : v ∈ Vx S m c) : 1 ≤ dep m c v := by
  obtain ⟨-, y, hy, hvy⟩ := mem_Vx.1 hv
  exact one_le_dep H.mpos (vertex_lt H hy hvy)

lemma mem_Vx_of (hx : x ∈ A0 S m c) (hy : y ∈ A0 S m c) (hxy : x + y ∈ A0 S m c) :
    x ∈ Vx S m c :=
  mem_Vx.2 ⟨hx, y, hy, hxy⟩

lemma mem_Vx_of' (hx : x ∈ A0 S m c) (hy : y ∈ A0 S m c) (hxy : x + y ∈ A0 S m c) :
    y ∈ Vx S m c :=
  mem_Vx.2 ⟨hy, x, hx, by rwa [Nat.add_comm]⟩

/-- Weak weights: a set of edge weights, each of a weak edge, has at most `ρ` elements. -/
lemma card_weak_le (H : Setup S m c) (T : Finset ℕ)
    (hT : ∀ z ∈ T, ∃ x ∈ A0 S m c, ∃ y ∈ A0 S m c, z = x + y ∧ z ∈ A0 S m c ∧
      dep m c x + dep m c y + 1 = qq m c) : T.card ≤ rho m c := by
  apply card_window_le H T
  · intro z hz
    obtain ⟨x, -, y, -, -, hz, -⟩ := hT z hz
    exact hz
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl, -, hw⟩ := hT z hz
    exact weak_window H hx hy hw

end EliahouH2

namespace EliahouH2

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- `b + w ∈ X` whenever `a + b + w ∈ X`-type sums occur: the summand `b + w` of `a + (b + w)`. -/
lemma right_sum_mem (H : Setup S m c) {a b w : ℕ} (ha : a ∈ A0 S m c) (hb : b ∈ A0 S m c)
    (hw : w ∈ A0 S m c) (h : a + b + w ∈ A0 S m c) : b + w ∈ A0 S m c := by
  apply summand_mem H (S.add_mem (A0_mem H hb) (A0_mem H hw)) (by have := A0_gt H hb; omega)
    (A0_mem H ha)
  rwa [show b + w + a = a + b + w by ring]

/-- In a star (every edge contains `x`), every vertex other than `2x` is primitive. -/
lemma star_prim (H : Setup S m c) {x : ℕ}
    (hstar : ∀ u ∈ A0 S m c, ∀ v ∈ A0 S m c, u + v ∈ A0 S m c → u = x ∨ v = x)
    {v : ℕ} (hv : v ∈ Vx S m c) (hv2 : v ≠ x + x) : v ∉ NA S m c := by
  intro hvN
  obtain ⟨-, a, ha, b, hb, rfl⟩ := (mem_NA_iff H).1 hvN
  obtain ⟨hvX, w, hw, hvw⟩ := mem_Vx.1 hv
  have hw0 := A0_gt H hw
  have h1 := hstar a ha b hb hvX
  have hbw : b + w ∈ A0 S m c := right_sum_mem H ha hb hw hvw
  have h2 := hstar a ha (b + w) hbw (by rwa [← Nat.add_assoc])
  have haw : a + w ∈ A0 S m c := by
    apply right_sum_mem H hb ha hw
    rwa [show b + a + w = a + b + w by ring]
  have h3 := hstar b hb (a + w) haw (by rwa [show b + (a + w) = a + b + w by ring])
  omega

/-- Eliahou §5.2 (all edges through one vertex): the core inequality. -/
theorem case_star (H : Setup S m c) (hq : 4 ≤ qq m c) (hA : 5 ≤ (NA S m c).card)
    {x : ℕ} (hstar : ∀ u ∈ A0 S m c, ∀ v ∈ A0 S m c, u + v ∈ A0 S m c → u = x ∨ v = x) :
    qq m c * (NA S m c).card ≤ S.embeddingDim * ∑ x ∈ A0 S m c, dep m c x + rho m c := by
  set n := (Vx S m c).card with hn
  -- |X ∩ D| ≤ n: every element of `X ∩ D` is `x + v` with `v` a vertex
  have hAle : (NA S m c).card ≤ n := by
    calc (NA S m c).card ≤ ((Vx S m c).image (fun v => x + v)).card := by
          apply Finset.card_le_card
          intro z hz
          obtain ⟨-, a, ha, b, hb, rfl⟩ := (mem_NA_iff H).1 hz
          have hab := NA_sub hz
          rw [Finset.mem_image]
          rcases hstar a ha b hb hab with rfl | rfl
          · exact ⟨b, mem_Vx_of' ha hb hab, rfl⟩
          · exact ⟨a, mem_Vx_of ha hb hab, Nat.add_comm _ _⟩
      _ ≤ n := Finset.card_image_le
  -- e ≥ n
  have hen : n ≤ S.embeddingDim := by
    have h := e_ge H ((Vx S m c).erase (x + x)) (fun v hv => by
      rw [Finset.mem_erase] at hv
      exact ⟨Vx_sub hv.2, star_prim H hstar hv.2 hv.1⟩)
    have h2 := Finset.pred_card_le_card_erase (s := Vx S m c) (a := x + x)
    omega
  -- a true edge `{x, y}` exists, so τ ≥ (q − 1) + (n − 2)
  obtain ⟨z, hz⟩ : (NA S m c).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨-, a, ha, b, hb, rfl⟩ := (mem_NA_iff H).1 hz
  have hab := NA_sub hz
  have hx : x ∈ A0 S m c := by
    rcases hstar a ha b hb hab with h | h
    · exact h ▸ ha
    · exact h ▸ hb
  -- choose the two endpoints `a, b`; if `a = b` the vertex `x` is loopy; we need a true edge.
  -- Among the ≥ 5 elements of `X ∩ D` at most one is `x + x`, so some is `x + y` with `y ≠ x`.
  obtain ⟨y, hy, hxy, hyx⟩ : ∃ y ∈ A0 S m c, x + y ∈ A0 S m c ∧ y ≠ x := by
    by_contra hcon
    push Not at hcon
    have : (NA S m c) ⊆ {x + x} := by
      intro z hz
      obtain ⟨-, a, ha, b, hb, rfl⟩ := (mem_NA_iff H).1 hz
      have hab := NA_sub hz
      rw [Finset.mem_singleton]
      rcases hstar a ha b hb hab with rfl | rfl
      · rw [hcon b hb hab]
      · rw [Nat.add_comm, hcon a ha (by rwa [Nat.add_comm])]
    have := Finset.card_le_card this
    rw [Finset.card_singleton] at this
    omega
  have hxV : x ∈ Vx S m c := mem_Vx_of hx hy hxy
  have hyV : y ∈ Vx S m c := mem_Vx_of' hx hy hxy
  have hpair : ({x, y} : Finset ℕ) ⊆ Vx S m c := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hxV
    · exact hyV
  have hτ := tau_ge ({x, y} : Finset ℕ) (Vx S m c) hpair Vx_sub (fun w hw => Vx_dep H hw)
  rw [Finset.sum_pair (Ne.symm hyx), Finset.card_pair (Ne.symm hyx)] at hτ
  have hedge := edge_bound H hx hy hxy
  -- q a ≤ q n ≤ n (q + n − 3) ≤ e τ
  set τ := ∑ x ∈ A0 S m c, dep m c x with hτdef
  have hn5 : 5 ≤ n := by omega
  have h1 : qq m c * (NA S m c).card ≤ qq m c * n := Nat.mul_le_mul_left _ hAle
  have h2 : qq m c + n - 3 ≤ τ := by omega
  have h3 : qq m c * n ≤ n * (qq m c + n - 3) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have h4 : n * (qq m c + n - 3) ≤ S.embeddingDim * τ :=
    Nat.mul_le_mul hen h2
  omega

end EliahouH2

namespace EliahouH2

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- Generalised star at `x`: every edge contains `x` or is a loop. -/
def GStar (S : AddSubmonoid ℕ) (m c x : ℕ) : Prop :=
  ∀ u ∈ A0 S m c, ∀ v ∈ A0 S m c, u + v ∈ A0 S m c → u = x ∨ v = x ∨ u = v

/-- Loopy vertices other than `x`. -/
noncomputable def Lout (S : AddSubmonoid ℕ) (m c x : ℕ) : Finset ℕ :=
  (A0 S m c).filter (fun t => t ≠ x ∧ t + t ∈ A0 S m c)

lemma mem_Lout {x t : ℕ} :
    t ∈ Lout S m c x ↔ t ∈ A0 S m c ∧ t ≠ x ∧ t + t ∈ A0 S m c := by
  unfold Lout
  rw [Finset.mem_filter]

lemma Lout_sub_Vx {x : ℕ} : Lout S m c x ⊆ Vx S m c := by
  intro t ht
  obtain ⟨htA, -, htt⟩ := mem_Lout.1 ht
  exact mem_Vx_of htA htA htt

/-- In a generalised star, a decomposable vertex is `2x`, or `2t` with `t` an outside loopy vertex
below `x`, or `3x` with `2x` an outside loopy vertex. -/
lemma gstar_VD (H : Setup S m c) {x : ℕ} (hg : GStar S m c x) {v : ℕ} (hv : v ∈ Vx S m c)
    (hvN : v ∈ NA S m c) :
    v = x + x ∨ (∃ t ∈ Lout S m c x, v = t + t ∧ t < x) ∨
      (v = x + x + x ∧ x + x ∈ Lout S m c x) := by
  obtain ⟨-, a, ha, b, hb, rfl⟩ := (mem_NA_iff H).1 hvN
  obtain ⟨hvX, w, hw, hvw⟩ := mem_Vx.1 hv
  have hw0 := A0_gt H hw
  have ha0 := A0_gt H ha
  have hb0 := A0_gt H hb
  have hbw : b + w ∈ A0 S m c := right_sum_mem H ha hb hw hvw
  have haw : a + w ∈ A0 S m c :=
    right_sum_mem H hb ha hw (by rwa [show b + a + w = a + b + w by ring])
  have h1 := hg a ha b hb hvX
  have h2 := hg a ha (b + w) hbw (by rwa [← Nat.add_assoc])
  have h3 := hg b hb (a + w) haw (by rwa [show b + (a + w) = a + b + w by ring])
  have h4 := hg (a + b) hvX w hw hvw
  by_cases hab : a = b
  · subst hab
    rcases h2 with h | h | h
    · left
      rw [h]
    · right; left
      exact ⟨a, mem_Lout.2 ⟨ha, by omega, hvX⟩, rfl, by omega⟩
    · omega
  · right; right
    have hv3 : a + b = x + x + x := by omega
    have hxx : x + x ∈ A0 S m c := by
      rcases (show b = x + x ∨ a = x + x by omega) with h | h
      · rw [h] at hb
        exact hb
      · rw [h] at ha
        exact ha
    have h4x : x + x + (x + x) ∈ A0 S m c := by
      have : x + x + (x + x) = a + b + w := by omega
      rw [this]
      exact hvw
    exact ⟨hv3, mem_Lout.2 ⟨hxx, by omega, h4x⟩⟩

/-- Eliahou-type count: at most `1 + ℓ` decomposable vertices in a generalised star. -/
lemma gstar_card_VD (H : Setup S m c) {x : ℕ} (hg : GStar S m c x) :
    ((Vx S m c).filter (· ∈ NA S m c)).card ≤ 1 + (Lout S m c x).card := by
  set T := (Vx S m c).filter (· ∈ NA S m c) with hT
  have key : ∀ v ∈ T.erase (x + x),
      (v % 2 = 0 ∧ v < x + x ∧ v / 2 ∈ Lout S m c x) ∨
        (v = x + x + x ∧ x + x ∈ Lout S m c x) := by
    intro v hv
    rw [Finset.mem_erase, hT, Finset.mem_filter] at hv
    rcases gstar_VD H hg hv.2.1 hv.2.2 with h | ⟨t, ht, rfl, htx⟩ | h
    · exact absurd h hv.1
    · left
      refine ⟨by omega, by omega, ?_⟩
      rw [show (t + t) / 2 = t by omega]
      exact ht
    · right
      exact h
  have h1 : (T.erase (x + x)).card ≤ (Lout S m c x).card := by
    apply Finset.card_le_card_of_injOn (fun v => if v = x + x + x then x + x else v / 2)
    · intro v hv
      rw [Finset.mem_coe] at hv
      rw [Finset.mem_coe]
      dsimp only
      rcases key v hv with ⟨h0, h1, h2⟩ | ⟨h0, h1⟩
      · rw [if_neg (by omega)]
        exact h2
      · rw [if_pos h0]
        exact h1
    · intro v1 hv1 v2 hv2 heq
      rw [Finset.mem_coe] at hv1 hv2
      have k1 := key v1 hv1
      have k2 := key v2 hv2
      simp only at heq
      split_ifs at heq <;> omega
  have h2 := Finset.pred_card_le_card_erase (s := T) (a := x + x)
  omega

/-- In a generalised star, `n ≤ e + ℓ`. -/
lemma gstar_e (H : Setup S m c) {x : ℕ} (hg : GStar S m c x) :
    (Vx S m c).card ≤ S.embeddingDim + (Lout S m c x).card := by
  have h1 := gstar_card_VD H hg
  set T := (Vx S m c).filter (· ∈ NA S m c) with hT
  have hTV : T ⊆ Vx S m c := Finset.filter_subset _ _
  have h2 := e_ge H (Vx S m c \ T) (fun v hv => by
    rw [Finset.mem_sdiff, hT, Finset.mem_filter] at hv
    exact ⟨Vx_sub hv.1, fun h => hv.2 ⟨hv.1, h⟩⟩)
  have h3 := Finset.card_sdiff_add_card_eq_card hTV
  omega

/-- In a generalised star, `X ∩ D ⊆ (x + V) ∪ 2 L`. -/
lemma gstar_NA_sub (H : Setup S m c) {x : ℕ} (hg : GStar S m c x) :
    NA S m c ⊆ (Vx S m c).image (fun v => x + v) ∪ (Lout S m c x).image (fun t => t + t) := by
  intro z hz
  obtain ⟨-, a, ha, b, hb, rfl⟩ := (mem_NA_iff H).1 hz
  have hab := NA_sub hz
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases hg a ha b hb hab with h | h | h
  · left
    exact ⟨b, mem_Vx_of' ha hb hab, by rw [h]⟩
  · left
    exact ⟨a, mem_Vx_of ha hb hab, by rw [h, Nat.add_comm]⟩
  · by_cases hax : a = x
    · left
      exact ⟨a, mem_Vx_of ha hb hab, by omega⟩
    · right
      have haa : a + a ∈ A0 S m c := by
        rw [← h] at hab
        exact hab
      exact ⟨a, mem_Lout.2 ⟨ha, hax, haa⟩, by rw [h]⟩

lemma gstar_img_card {x : ℕ} :
    ((Vx S m c).image (fun v => x + v) ∪ (Lout S m c x).image (fun t => t + t)).card ≤
      (Vx S m c).card + (Lout S m c x).card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

/-- In a generalised star, `a ≤ n + ℓ`. -/
lemma gstar_NA (H : Setup S m c) {x : ℕ} (hg : GStar S m c x) :
    (NA S m c).card ≤ (Vx S m c).card + (Lout S m c x).card :=
  (Finset.card_le_card (gstar_NA_sub H hg)).trans gstar_img_card

end EliahouH2

namespace EliahouH2

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- Loopy elements have depth at least `(q − 1)/2`: `|T| (q − 1) ≤ 2 Σ_T δ`. -/
lemma loopy_sum_ge (H : Setup S m c) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t ∈ A0 S m c ∧ t + t ∈ A0 S m c) :
    T.card * (qq m c - 1) ≤ 2 * ∑ t ∈ T, dep m c t := by
  rw [Finset.mul_sum]
  have := Finset.card_nsmul_le_sum T (fun t => 2 * dep m c t) (qq m c - 1) (fun t ht => by
    obtain ⟨htA, htt⟩ := hT t ht
    have := edge_bound H htA htA htt
    omega)
  simpa [smul_eq_mul] using this

/-- With `|X ∩ D| ≥ 5`, `τ ≤ 2q − 1` and `q ≥ 4` there is a true edge. -/
lemma exists_TE (H : Setup S m c) (hq : 4 ≤ qq m c) (hA5 : 5 ≤ (NA S m c).card)
    (hτ : ∑ x ∈ A0 S m c, dep m c x + 1 ≤ 2 * qq m c) :
    ∃ u ∈ A0 S m c, ∃ v ∈ A0 S m c, u ≠ v ∧ u + v ∈ A0 S m c := by
  by_contra hno
  push Not at hno
  set Lp := (A0 S m c).filter (fun u => u + u ∈ A0 S m c) with hLp
  have hsub : NA S m c ⊆ Lp.image (fun u => u + u) := by
    intro z hz
    obtain ⟨-, a, ha, b, hb, rfl⟩ := (mem_NA_iff H).1 hz
    have hab := NA_sub hz
    have heq : a = b := by
      by_contra hne
      exact hno a ha b hb hne hab
    rw [Finset.mem_image]
    refine ⟨a, ?_, by rw [heq]⟩
    rw [hLp, Finset.mem_filter]
    refine ⟨ha, ?_⟩
    rw [← heq] at hab
    exact hab
  have h1 : (NA S m c).card ≤ Lp.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 := loopy_sum_ge H Lp (fun t ht => by
    rw [hLp, Finset.mem_filter] at ht
    exact ht)
  have h3 : ∑ t ∈ Lp, dep m c t ≤ ∑ x ∈ A0 S m c, dep m c x :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h4 : 5 * (qq m c - 1) ≤ Lp.card * (qq m c - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

lemma arith_l1 (n q : ℕ) (hn : 5 ≤ n) (hq : 4 ≤ q) :
    2 * (q * (n + 1)) ≤ (n - 1) * (3 * q + 2 * n - 9) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 4 := ⟨q - 4, by omega⟩
  rw [show k + 5 - 1 = k + 4 by omega,
    show 3 * (p + 4) + 2 * (k + 5) - 9 = 3 * p + 2 * k + 13 by omega]
  ring_nf
  nlinarith

/-- A weak edge forces `ρ ≥ 1`. -/
lemma rho_pos_of_weak (H : Setup S m c) {x y : ℕ} (hx : x ∈ A0 S m c) (hy : y ∈ A0 S m c)
    (hxy : x + y ∈ A0 S m c) (hw : dep m c x + dep m c y + 1 = qq m c) : 1 ≤ rho m c := by
  have := card_weak_le H {x + y} (fun z hz => by
    rw [Finset.mem_singleton] at hz
    exact ⟨x, hx, y, hy, hz, hz ▸ hxy, hw⟩)
  rwa [Finset.card_singleton] at this

/-- Generalised star at `x` (every edge contains `x` or is a loop): the core inequality. -/
theorem case_gstar (H : Setup S m c) (hq : 4 ≤ qq m c) (he4 : 4 ≤ S.embeddingDim)
    (hA : S.embeddingDim + 1 ≤ (NA S m c).card) (hA2 : (NA S m c).card ≤ 2 * S.embeddingDim)
    (hτ : ∑ x ∈ A0 S m c, dep m c x + 1 ≤ 2 * qq m c) {x : ℕ} (hx : x ∈ A0 S m c)
    (hg : GStar S m c x) :
    qq m c * (NA S m c).card ≤ S.embeddingDim * ∑ x ∈ A0 S m c, dep m c x + rho m c := by
  have hNA : (NA S m c).card ≤ (Vx S m c).card + (Lout S m c x).card := gstar_NA H hg
  have hE : (Vx S m c).card ≤ S.embeddingDim + (Lout S m c x).card := gstar_e H hg
  have hLV : Lout S m c x ⊆ Vx S m c := Lout_sub_Vx
  have hxL : x ∉ Lout S m c x := fun h => (mem_Lout.1 h).2.1 rfl
  have hLl : ∀ t ∈ Lout S m c x, t ∈ A0 S m c ∧ t + t ∈ A0 S m c := fun t ht =>
    ⟨(mem_Lout.1 ht).1, (mem_Lout.1 ht).2.2⟩
  have heτ : 4 * ∑ x ∈ A0 S m c, dep m c x ≤
      S.embeddingDim * ∑ x ∈ A0 S m c, dep m c x := Nat.mul_le_mul_right _ he4
  rcases Nat.eq_zero_or_pos (Lout S m c x).card with h0 | hpos
  · -- no outside loop: a star
    apply case_star H hq (by omega) (x := x)
    intro u hu v hv huv
    rcases hg u hu v hv huv with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · left
      by_contra hux
      have huu : u + u ∈ A0 S m c := by
        rw [← h] at huv
        exact huv
      have : u ∈ Lout S m c x := mem_Lout.2 ⟨hu, hux, huu⟩
      have := Finset.card_pos.2 ⟨u, this⟩
      omega
  by_cases hAy : ∃ y ∈ A0 S m c, y ≠ x ∧ y ∉ Lout S m c x ∧ x + y ∈ A0 S m c
  · -- a true edge `{x, y}` with `y` not loopy
    obtain ⟨y, hy, hyx, hyL, hxy⟩ := hAy
    have hxU : x ∉ insert y (Lout S m c x) := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hyx h.symm
      · exact hxL h
    have hUV : insert x (insert y (Lout S m c x)) ⊆ Vx S m c := by
      intro u hu
      rw [Finset.mem_insert, Finset.mem_insert] at hu
      rcases hu with rfl | rfl | hu
      · exact mem_Vx_of hx hy hxy
      · exact mem_Vx_of' hx hy hxy
      · exact hLV hu
    have hτU := tau_ge _ (Vx S m c) hUV Vx_sub (fun w hw => Vx_dep H hw)
    have hUn := Finset.card_le_card hUV
    rw [Finset.sum_insert hxU, Finset.sum_insert hyL, Finset.card_insert_of_notMem hxU,
      Finset.card_insert_of_notMem hyL] at hτU
    rw [Finset.card_insert_of_notMem hxU, Finset.card_insert_of_notMem hyL] at hUn
    have hed := edge_bound H hx hy hxy
    have hL := loopy_sum_ge H (Lout S m c x) hLl
    rcases (show (Lout S m c x).card = 1 ∨ 2 ≤ (Lout S m c x).card by omega) with h1 | h2
    · rw [h1] at hL hNA hE hτU hUn
      have h2τ : 3 * qq m c + 2 * (Vx S m c).card ≤ 2 * ∑ x ∈ A0 S m c, dep m c x + 9 := by
        omega
      rcases (show (Vx S m c).card ≤ 4 ∨ 5 ≤ (Vx S m c).card by omega) with hn4 | hn5
      · have ha5 : (NA S m c).card = 5 := by omega
        rw [ha5]
        omega
      · -- 2 e τ ≥ (n − 1)(3q + 2n − 9) ≥ 2 q (n + 1) ≥ 2 q a
        set n := (Vx S m c).card
        set e := S.embeddingDim
        set q := qq m c
        set τ := ∑ x ∈ A0 S m c, dep m c x
        set a := (NA S m c).card
        have k1 : e * (3 * q + 2 * n) ≤ e * (2 * τ + 9) := Nat.mul_le_mul_left _ h2τ
        have k2 : q * a ≤ q * (n + 1) := Nat.mul_le_mul_left _ (by omega)
        have k3 : (n - 1) * (3 * q + 2 * n - 9) ≤ e * (3 * q + 2 * n - 9) :=
          Nat.mul_le_mul_right _ (by omega)
        have k4 : 2 * (q * (n + 1)) ≤ (n - 1) * (3 * q + 2 * n - 9) := arith_l1 n q hn5 hq
        have k5 : e * (3 * q + 2 * n) = e * (3 * q + 2 * n - 9) + e * 9 := by
          rw [← Nat.mul_add]
          congr 1
          omega
        have k6 : e * (2 * τ + 9) = 2 * (e * τ) + 9 * e := by ring
        omega
    · -- two or more outside loops: ℓ = 2 and n ≤ 5
      have k1 : (Lout S m c x).card * (qq m c - 1) =
          ((Lout S m c x).card - 2) * (qq m c - 1) + 2 * (qq m c - 1) := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have k2 : ((Lout S m c x).card - 2) * 3 ≤ ((Lout S m c x).card - 2) * (qq m c - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hl2 : (Lout S m c x).card = 2 := by omega
      have hn5 : (Vx S m c).card ≤ 5 := by omega
      rcases (show (NA S m c).card = 5 ∨ (NA S m c).card = 6 ∨ (NA S m c).card = 7 by omega)
        with h | h | h <;> rw [h] <;> omega
  · -- every true-edge partner of `x` is loopy: `V ⊆ {x} ∪ L`
    push Not at hAy
    have hVsub : Vx S m c ⊆ insert x (Lout S m c x) := by
      intro v hv
      obtain ⟨hvA, w, hw, hvw⟩ := mem_Vx.1 hv
      rw [Finset.mem_insert]
      by_cases hvx : v = x
      · exact Or.inl hvx
      right
      rcases hg v hvA w hw hvw with h | h | h
      · exact absurd h hvx
      · by_contra hvL
        exact hAy v hvA hvx hvL (by rw [← h, Nat.add_comm]; exact hvw)
      · have hvv : v + v ∈ A0 S m c := by
          rw [← h] at hvw
          exact hvw
        exact mem_Lout.2 ⟨hvA, hvx, hvv⟩
    have hn := (Finset.card_le_card hVsub).trans (Finset.card_insert_le _ _)
    obtain ⟨u, hu, v, hv, huv, huvA⟩ := exists_TE H hq (by omega) hτ
    -- the true edge is `{x, y}` with `y` loopy
    obtain ⟨y, hy, hyx, hxy⟩ : ∃ y ∈ A0 S m c, y ≠ x ∧ x + y ∈ A0 S m c := by
      rcases hg u hu v hv huvA with h | h | h
      · exact ⟨v, hv, fun h' => huv (h.trans h'.symm), by rw [← h]; exact huvA⟩
      · exact ⟨u, hu, fun h' => huv (h'.trans h.symm), by rw [← h, Nat.add_comm]; exact huvA⟩
      · exact absurd h huv
    have hyL : y ∈ Lout S m c x := by
      by_contra hyL
      exact hAy y hy hyx hyL hxy
    have hxV : x ∈ Vx S m c := mem_Vx_of hx hy hxy
    have hUV : insert x (Lout S m c x) ⊆ Vx S m c := by
      intro w hw
      rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact hxV
      · exact hLV hw
    have hτU := tau_ge _ (Vx S m c) hUV Vx_sub (fun w hw => Vx_dep H hw)
    rw [Finset.sum_insert hxL, ← Finset.add_sum_erase _ _ hyL] at hτU
    have hL := loopy_sum_ge H ((Lout S m c x).erase y) (fun t ht => hLl t (Finset.mem_of_mem_erase ht))
    rw [Finset.card_erase_of_mem hyL] at hL
    have hed := edge_bound H hx hy hxy
    have hl3 : (Lout S m c x).card ≤ 3 := by
      by_contra hl
      have : 3 * (qq m c - 1) ≤ ((Lout S m c x).card - 1) * (qq m c - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hl2 : 2 ≤ (Lout S m c x).card := by omega
    rcases (show (Lout S m c x).card = 2 ∨ (Lout S m c x).card = 3 by omega) with hl | hl
    · rw [hl] at hL hNA hn
      have ha5 : (NA S m c).card = 5 := by omega
      have he : S.embeddingDim = 4 := by omega
      rw [ha5, he]
      rcases (show dep m c x + dep m c y + 1 = qq m c ∨ qq m c ≤ dep m c x + dep m c y by omega)
        with hw | hw
      · have := rho_pos_of_weak H hx hy hxy hw
        have h3 : 3 * (qq m c - 1) ≤ 2 * ∑ x ∈ A0 S m c, dep m c x := by omega
        rcases (show qq m c = 4 ∨ 5 ≤ qq m c by omega) with hq4 | hq5
        · rw [hq4] at h3 ⊢
          omega
        · omega
      · omega
    · rw [hl] at hL hNA hn
      rcases (show (NA S m c).card ≤ 6 ∨ (NA S m c).card = 7 by omega) with ha | ha
      · rcases (show (NA S m c).card = 5 ∨ (NA S m c).card = 6 by omega) with h | h <;>
          rw [h] <;> omega
      rw [ha]
      rcases (show 5 ≤ S.embeddingDim ∨ S.embeddingDim = 4 by omega) with he | he
      · have : 5 * ∑ x ∈ A0 S m c, dep m c x ≤
            S.embeddingDim * ∑ x ∈ A0 S m c, dep m c x := Nat.mul_le_mul_right _ he
        omega
      rw [he]
      rcases (show 2 * qq m c ≤ ∑ x ∈ A0 S m c, dep m c x + 1 ∨
          ∑ x ∈ A0 S m c, dep m c x + 2 = 2 * qq m c by omega) with hτ1 | hτ2
      · omega
      -- tight: τ = 2q − 2, every depth is (q − 1)/2, every edge is weak, so ρ ≥ a = 7
      have hxy1 : dep m c x + dep m c y + 1 = qq m c := by omega
      have hdt : ∀ t ∈ (Lout S m c x).erase y, 2 * dep m c t + 1 = qq m c := by
        intro t ht
        have htL := Finset.mem_of_mem_erase ht
        have h1 := loopy_sum_ge H (((Lout S m c x).erase y).erase t)
          (fun s hs => hLl s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)))
        rw [Finset.card_erase_of_mem ht, Finset.card_erase_of_mem hyL, hl] at h1
        norm_num at h1
        have h2 := Finset.add_sum_erase _ (fun t => dep m c t) ht
        have h3 := edge_bound H (hLl t htL).1 (hLl t htL).1 (hLl t htL).2
        omega
      obtain ⟨t, ht⟩ : ((Lout S m c x).erase y).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hyL, hl]
        norm_num
      have htL := Finset.mem_of_mem_erase ht
      have hImg := gstar_NA_sub H hg
      have hcI := gstar_img_card (S := S) (m := m) (c := c) (x := x)
      have heq := Finset.eq_of_subset_of_card_le hImg (by omega)
      have hxt : x + t ∈ A0 S m c := by
        apply NA_sub
        rw [heq]
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨t, hLV htL, rfl⟩)
      have hxt' := edge_bound H hx (hLl t htL).1 hxt
      have hdt' := hdt t ht
      have hyy := edge_bound H hy hy (hLl y hyL).2
      have hdx : 2 * dep m c x + 1 = qq m c := by omega
      have hdy : 2 * dep m c y + 1 = qq m c := by omega
      have hall : ∀ u ∈ Vx S m c, 2 * dep m c u + 1 = qq m c := by
        intro u hu
        rcases Finset.mem_insert.1 (hVsub hu) with rfl | huL
        · exact hdx
        · by_cases huy : u = y
          · rw [huy]
            exact hdy
          · exact hdt u (Finset.mem_erase.2 ⟨huy, huL⟩)
      have hρ : (NA S m c).card ≤ rho m c := by
        apply card_weak_le H
        intro z hz
        obtain ⟨-, u, hu, v, hv, rfl⟩ := (mem_NA_iff H).1 hz
        have huv := NA_sub hz
        have h1 := hall u (mem_Vx_of hu hv huv)
        have h2 := hall v (mem_Vx_of' hu hv huv)
        exact ⟨u, hu, v, hv, rfl, huv, by omega⟩
      omega

end EliahouH2

namespace EliahouH2

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- The sum of an unordered pair. -/
def addSym : Sym2 ℕ → ℕ := Sym2.lift ⟨fun x y => x + y, fun x y => Nat.add_comm x y⟩

/-- Sums of two (possibly equal) elements of `T`. -/
def Img2 (T : Finset ℕ) : Finset ℕ := T.sym2.image addSym

lemma add_mem_Img2 {T : Finset ℕ} {x y : ℕ} (hx : x ∈ T) (hy : y ∈ T) : x + y ∈ Img2 T := by
  unfold Img2
  rw [Finset.mem_image]
  exact ⟨s(x, y), Finset.mk_mem_sym2_iff.2 ⟨hx, hy⟩, rfl⟩

lemma mem_Img2 {T : Finset ℕ} {z : ℕ} (hz : z ∈ Img2 T) : ∃ x ∈ T, ∃ y ∈ T, z = x + y := by
  unfold Img2 at hz
  rw [Finset.mem_image] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  induction s using Sym2.ind with
  | h x y =>
    rw [Finset.mk_mem_sym2_iff] at hs
    exact ⟨x, hs.1, y, hs.2, rfl⟩

lemma card_Img2 (T : Finset ℕ) : (Img2 T).card ≤ Nat.choose (T.card + 1) 2 :=
  Finset.card_image_le.trans (Finset.card_sym2 T).le

lemma Img2_mono {T T' : Finset ℕ} (h : T ⊆ T') : Img2 T ⊆ Img2 T' := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Img2 hz
  exact add_mem_Img2 (h hx) (h hy)

/-- Every element of `X ∩ D` is the weight of an edge between two vertices. -/
lemma NA_sub_Img2 (H : Setup S m c) : NA S m c ⊆ Img2 (Vx S m c) := by
  intro z hz
  obtain ⟨-, a, ha, b, hb, rfl⟩ := (mem_NA_iff H).1 hz
  have hab := NA_sub hz
  exact add_mem_Img2 (mem_Vx_of ha hb hab) (mem_Vx_of' ha hb hab)

/-- Eliahou Props 52/53 in one: a decomposable vertex `u` can be removed from the graph without losing
weights, except the single weight `3w` when `u = 2w`. -/
lemma NA_sub_dv (H : Setup S m c) {u : ℕ} (huN : u ∈ NA S m c) :
    NA S m c ⊆ Img2 ((Vx S m c).erase u) ∪ (if u % 2 = 0 then {u + u / 2} else ∅) := by
  obtain ⟨-, w, hw, v, hv, hwv⟩ := (mem_NA_iff H).1 huN
  have hw0 := A0_gt H hw
  have hv0 := A0_gt H hv
  have key : ∀ y ∈ A0 S m c, u + y ∈ A0 S m c →
      u + y ∈ Img2 ((Vx S m c).erase u) ∨ (w = v ∧ y = v) := by
    intro y hy huy
    have hy0 := A0_gt H hy
    by_cases hyv : y = v
    · by_cases hwv' : w = v
      · exact Or.inr ⟨hwv', hyv⟩
      · left
        have h2v : v + v ∈ A0 S m c := by
          apply summand_mem H (S.add_mem (A0_mem H hv) (A0_mem H hv)) (by omega) (A0_mem H hw)
          rw [show v + v + w = u + y by omega]
          exact huy
        have hsum : w + (v + v) ∈ A0 S m c := by
          rw [show w + (v + v) = u + y by omega]
          exact huy
        rw [show u + y = w + (v + v) by omega]
        exact add_mem_Img2 (Finset.mem_erase.2 ⟨by omega, mem_Vx_of hw h2v hsum⟩)
          (Finset.mem_erase.2 ⟨by omega, mem_Vx_of' hw h2v hsum⟩)
    · left
      have hyw : y + w ∈ A0 S m c := by
        apply summand_mem H (S.add_mem (A0_mem H hy) (A0_mem H hw)) (by omega) (A0_mem H hv)
        rw [show y + w + v = u + y by omega]
        exact huy
      have hsum : y + w + v ∈ A0 S m c := by
        rw [show y + w + v = u + y by omega]
        exact huy
      rw [show u + y = y + w + v by omega]
      exact add_mem_Img2 (Finset.mem_erase.2 ⟨by omega, mem_Vx_of hyw hv hsum⟩)
        (Finset.mem_erase.2 ⟨by omega, mem_Vx_of' hyw hv hsum⟩)
  intro z hz
  obtain ⟨-, x, hx, y, hy, rfl⟩ := (mem_NA_iff H).1 hz
  have hxy := NA_sub hz
  rw [Finset.mem_union]
  by_cases hxu : x = u
  · rw [hxu] at hxy ⊢
    rcases key y hy hxy with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [if_pos (by omega), Finset.mem_singleton]
      omega
  · by_cases hyu : y = u
    · have hux : u + x ∈ A0 S m c := by
        rw [← hyu, Nat.add_comm]
        exact hxy
      rw [hyu, Nat.add_comm]
      rcases key x hx hux with h | ⟨h1, h2⟩
      · exact Or.inl h
      · right
        rw [if_pos (by omega), Finset.mem_singleton]
        omega
    · exact Or.inl (add_mem_Img2 (Finset.mem_erase.2 ⟨hxu, mem_Vx_of hx hy hxy⟩)
        (Finset.mem_erase.2 ⟨hyu, mem_Vx_of' hx hy hxy⟩))

/-- With a decomposable vertex, `a ≤ C(n, 2) + 1`. -/
lemma card_NA_dv (H : Setup S m c) {u : ℕ} (hu : u ∈ Vx S m c) (huN : u ∈ NA S m c) :
    (NA S m c).card ≤ Nat.choose (Vx S m c).card 2 + 1 := by
  have h := Finset.card_le_card (NA_sub_dv H huN)
  have h1 := Finset.card_union_le (Img2 ((Vx S m c).erase u))
    (if u % 2 = 0 then ({u + u / 2} : Finset ℕ) else ∅)
  have h2 := card_Img2 ((Vx S m c).erase u)
  rw [Finset.card_erase_of_mem hu] at h2
  have h3 : (if u % 2 = 0 then ({u + u / 2} : Finset ℕ) else ∅).card ≤ 1 := by
    split_ifs <;> simp
  have h4 : (Vx S m c).card - 1 + 1 = (Vx S m c).card := by
    have := Finset.card_pos.2 ⟨u, hu⟩
    omega
  rw [h4] at h2
  omega

/-- If every vertex has depth exactly `(q − 1)/2`, every edge is weak and `a ≤ ρ`. -/
lemma card_le_rho_of_exact (H : Setup S m c)
    (hall : ∀ u ∈ Vx S m c, 2 * dep m c u + 1 = qq m c) : (NA S m c).card ≤ rho m c := by
  apply card_weak_le H
  intro z hz
  obtain ⟨-, u, hu, v, hv, rfl⟩ := (mem_NA_iff H).1 hz
  have huv := NA_sub hz
  have h1 := hall u (mem_Vx_of hu hv huv)
  have h2 := hall v (mem_Vx_of' hu hv huv)
  exact ⟨u, hu, v, hv, rfl, huv, by omega⟩

/-- Final arithmetic when `a ≤ ρ`: `q a ≤ e τ + ρ` as soon as `τ ≥ 2q − 2`. -/
lemma W_of_rho (q a e τ ρ : ℕ) (ha : a ≤ ρ) (hae : a ≤ 2 * e) (hτ : 2 * q ≤ τ + 2) :
    q * a ≤ e * τ + ρ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have h1 : (q - 1) * a ≤ (q - 1) * (2 * e) := Nat.mul_le_mul_left _ hae
  have h2 : e * (2 * q - 2) ≤ e * τ := Nat.mul_le_mul_left _ (by omega)
  have h3 : (q - 1) * (2 * e) = e * (2 * q - 2) := by
    rw [show 2 * q - 2 = 2 * (q - 1) by omega]
    ring
  have h4 : q * a = (q - 1) * a + a := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  omega

end EliahouH2

namespace EliahouH2

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- A singleton kept only under a condition. -/
lemma card_sf (x : ℕ) (P : Prop) [Decidable P] :
    (({x} : Finset ℕ).filter (fun _ => P)).card ≤ if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

lemma arith_W1 (q a e τ ρ N r : ℕ) (hq : 1 ≤ q) (hr : a + r = 2 * e) (hρ : a ≤ ρ + N)
    (hτ : 2 * q ≤ τ + 1) (hN : N ≤ (q - 1) * r + e) : q * a ≤ e * τ + ρ := by
  have k1 : e * (2 * q - 1) ≤ e * τ := Nat.mul_le_mul_left _ (by omega)
  have k2 : e * (2 * q - 1) + e = 2 * (e * q) := by
    rw [show 2 * (e * q) = e * (2 * q - 1 + 1) by
      rw [show 2 * q - 1 + 1 = 2 * q by omega]
      ring]
    ring
  have k3 : (q - 1) * r + r = q * r := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have k4 : q * a + q * r = 2 * (e * q) := by
    rw [← Nat.mul_add, hr]
    ring
  omega

lemma arith_W2 (q a e τ ρ N r : ℕ) (hq : 1 ≤ q) (hr : a + r = 2 * e) (hρ : a ≤ ρ + N)
    (hτ : 2 * q ≤ τ + 2) (hN : N ≤ (q - 1) * r) : q * a ≤ e * τ + ρ := by
  have k1 : e * (2 * q - 2) ≤ e * τ := Nat.mul_le_mul_left _ (by omega)
  have k2 : e * (2 * q - 2) + 2 * e = 2 * (e * q) := by
    rw [show 2 * (e * q) = e * (2 * q - 2 + 2) by
      rw [show 2 * q - 2 + 2 = 2 * q by omega]
      ring]
    ring
  have k3 : (q - 1) * r + r = q * r := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have k4 : q * a + q * r = 2 * (e * q) := by
    rw [← Nat.mul_add, hr]
    ring
  omega

/-- Normal pairs inside `{x1, x2, x3, x4}` are covered by ten conditional singletons. -/
lemma N_cover {x1 x2 x3 x4 q : ℕ} (Nn : Finset ℕ) (d : ℕ → ℕ)
    (hnorm : ∀ z ∈ Nn, ∃ x ∈ ({x1, x2, x3, x4} : Finset ℕ), ∃ y ∈ ({x1, x2, x3, x4} : Finset ℕ),
      z = x + y ∧ q ≤ d x + d y) :
    Nn.card ≤
      (if q ≤ 2 * d x1 then 1 else 0) + (if q ≤ 2 * d x2 then 1 else 0) +
      (if q ≤ 2 * d x3 then 1 else 0) + (if q ≤ 2 * d x4 then 1 else 0) +
      (if q ≤ d x1 + d x2 then 1 else 0) + (if q ≤ d x3 + d x4 then 1 else 0) +
      (if q ≤ d x1 + d x3 then 1 else 0) + (if q ≤ d x2 + d x4 then 1 else 0) +
      (if q ≤ d x1 + d x4 then 1 else 0) + (if q ≤ d x2 + d x3 then 1 else 0) := by
  set C : Finset ℕ :=
    (({x1 + x1} : Finset ℕ).filter (fun _ => q ≤ 2 * d x1)) ∪
    (({x2 + x2} : Finset ℕ).filter (fun _ => q ≤ 2 * d x2)) ∪
    (({x3 + x3} : Finset ℕ).filter (fun _ => q ≤ 2 * d x3)) ∪
    (({x4 + x4} : Finset ℕ).filter (fun _ => q ≤ 2 * d x4)) ∪
    (({x1 + x2} : Finset ℕ).filter (fun _ => q ≤ d x1 + d x2)) ∪
    (({x3 + x4} : Finset ℕ).filter (fun _ => q ≤ d x3 + d x4)) ∪
    (({x1 + x3} : Finset ℕ).filter (fun _ => q ≤ d x1 + d x3)) ∪
    (({x2 + x4} : Finset ℕ).filter (fun _ => q ≤ d x2 + d x4)) ∪
    (({x1 + x4} : Finset ℕ).filter (fun _ => q ≤ d x1 + d x4)) ∪
    (({x2 + x3} : Finset ℕ).filter (fun _ => q ≤ d x2 + d x3)) with hC
  have hNC : Nn ⊆ C := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl, hge⟩ := hnorm z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rw [hC]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, or_assoc]
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      (repeat (first | exact Or.inl ⟨by omega, by omega⟩ | apply Or.inr)) <;>
      exact ⟨by omega, by omega⟩
  refine (Finset.card_le_card hNC).trans ?_
  rw [hC]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_sf _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_sf _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_sf _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_sf _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_sf _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_sf _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_sf _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_sf _ _))
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_sf _ _))
  exact card_sf _ _

lemma ite_le_one (P : Prop) [Decidable P] : (if P then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

lemma ite_eq_zero (P : Prop) [Decidable P] (h : ¬ P) : (if P then 1 else 0) = 0 := by
  simp [h]

/-- The counting bounds on normal weights used in the two-disjoint-edges case. -/
lemma N_bounds (q d1 d2 d3 d4 N : ℕ)
    (hN : N ≤
      (if q ≤ 2 * d1 then 1 else 0) + (if q ≤ 2 * d2 then 1 else 0) +
      (if q ≤ 2 * d3 then 1 else 0) + (if q ≤ 2 * d4 then 1 else 0) +
      (if q ≤ d1 + d2 then 1 else 0) + (if q ≤ d3 + d4 then 1 else 0) +
      (if q ≤ d1 + d3 then 1 else 0) + (if q ≤ d2 + d4 then 1 else 0) +
      (if q ≤ d1 + d4 then 1 else 0) + (if q ≤ d2 + d3 then 1 else 0))
    (b12 : q ≤ d1 + d2 + 1) (b34 : q ≤ d3 + d4 + 1) (hs : d1 + d2 + d3 + d4 + 1 ≤ 2 * q)
    (p1 : 1 ≤ d1) (p2 : 1 ≤ d2) (p3 : 1 ≤ d3) (p4 : 1 ≤ d4) (hq : 4 ≤ q) :
    N ≤ 6 ∧ (d1 + d2 + d3 + d4 + 2 ≤ 2 * q → N ≤ 4) ∧
      (d1 + d2 + d3 + d4 + 2 ≤ 2 * q → q = 4 → N ≤ 3) ∧
      (q ≤ 2 * d1 + 1 → q ≤ 2 * d2 + 1 → q ≤ 2 * d3 + 1 → q ≤ 2 * d4 + 1 → N ≤ 4) := by
  have m1 : (if q ≤ d1 + d2 then 1 else 0) + (if q ≤ d3 + d4 then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have m2 : (if q ≤ d1 + d3 then 1 else 0) + (if q ≤ d2 + d4 then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have m3 : (if q ≤ d1 + d4 then 1 else 0) + (if q ≤ d2 + d3 then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have l4 : (if q ≤ 2 * d1 then 1 else 0) + (if q ≤ 2 * d2 then 1 else 0) +
      (if q ≤ 2 * d3 then 1 else 0) + (if q ≤ 2 * d4 then 1 else 0) ≤ 3 := by
    split_ifs <;> omega
  refine ⟨by omega, fun h0 => ?_, fun h0 hq4 => ?_, fun l1 l2 l3 l4' => ?_⟩
  · have z1 := ite_eq_zero (q ≤ d1 + d2) (by omega)
    have z2 := ite_eq_zero (q ≤ d3 + d4) (by omega)
    have j12 : (if q ≤ 2 * d1 then 1 else 0) + (if q ≤ 2 * d2 then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have j34 : (if q ≤ 2 * d3 then 1 else 0) + (if q ≤ 2 * d4 then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    omega
  · have z1 := ite_eq_zero (q ≤ d1 + d2) (by omega)
    have z2 := ite_eq_zero (q ≤ d3 + d4) (by omega)
    have j12 : (if q ≤ 2 * d1 then 1 else 0) + (if q ≤ 2 * d2 then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have j34 : (if q ≤ 2 * d3 then 1 else 0) + (if q ≤ 2 * d4 then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have tx : (if q ≤ d1 + d3 then 1 else 0) + (if q ≤ d2 + d4 then 1 else 0) +
        (if q ≤ d1 + d4 then 1 else 0) + (if q ≤ d2 + d3 then 1 else 0) ≤ 1 := by
      subst hq4
      split_ifs <;> omega
    omega
  · have j : (if q ≤ 2 * d1 then 1 else 0) + (if q ≤ 2 * d2 then 1 else 0) +
        (if q ≤ 2 * d3 then 1 else 0) + (if q ≤ 2 * d4 then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    omega

/-- Two disjoint true edges `{x1, x2}`, `{x3, x4}` (Eliahou's `k = 4`): the core inequality. -/
theorem case_TT (H : Setup S m c) (hq : 4 ≤ qq m c) (he4 : 4 ≤ S.embeddingDim)
    (hA : S.embeddingDim + 1 ≤ (NA S m c).card) (hA2 : (NA S m c).card ≤ 2 * S.embeddingDim)
    (hτ : ∑ x ∈ A0 S m c, dep m c x + 1 ≤ 2 * qq m c)
    {x1 x2 x3 x4 : ℕ} (h1 : x1 ∈ A0 S m c) (h2 : x2 ∈ A0 S m c) (h3 : x3 ∈ A0 S m c)
    (h4 : x4 ∈ A0 S m c) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h23 : x2 ≠ x3)
    (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) (e12 : x1 + x2 ∈ A0 S m c) (e34 : x3 + x4 ∈ A0 S m c) :
    qq m c * (NA S m c).card ≤ S.embeddingDim * ∑ x ∈ A0 S m c, dep m c x + rho m c := by
  have v1 := mem_Vx_of h1 h2 e12
  have v2 := mem_Vx_of' h1 h2 e12
  have v3 := mem_Vx_of h3 h4 e34
  have v4 := mem_Vx_of' h3 h4 e34
  have d1 := Vx_dep H v1
  have d2 := Vx_dep H v2
  have d3 := Vx_dep H v3
  have d4 := Vx_dep H v4
  have b12 := edge_bound H h1 h2 e12
  have b34 := edge_bound H h3 h4 e34
  have hn1 : x1 ∉ ({x2, x3, x4} : Finset ℕ) := by simp [h12, h13, h14]
  have hn2 : x2 ∉ ({x3, x4} : Finset ℕ) := by simp [h23, h24]
  have hUV : ({x1, x2, x3, x4} : Finset ℕ) ⊆ Vx S m c := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have hUc : ({x1, x2, x3, x4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_pair h34]
  have hUs : ∑ u ∈ ({x1, x2, x3, x4} : Finset ℕ), dep m c u =
      dep m c x1 + dep m c x2 + dep m c x3 + dep m c x4 := by
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_pair h34]
    ring
  have hτU := tau_ge _ (Vx S m c) hUV Vx_sub (fun w hw => Vx_dep H hw)
  rw [hUs, hUc] at hτU
  have hnU := Finset.card_le_card hUV
  rw [hUc] at hnU
  -- a vertex outside `U` has depth 1 and lies in no normal pair
  have hout : ∀ y ∈ Vx S m c, y ∉ ({x1, x2, x3, x4} : Finset ℕ) →
      dep m c x1 + dep m c x2 + dep m c x3 + dep m c x4 + dep m c y ≤
        ∑ x ∈ A0 S m c, dep m c x := by
    intro y hy hyU
    have hsub : insert y ({x1, x2, x3, x4} : Finset ℕ) ⊆ Vx S m c := by
      intro u hu
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact hy
      · exact hUV hu
    have := tau_ge _ (Vx S m c) hsub Vx_sub (fun w hw => Vx_dep H hw)
    rw [Finset.sum_insert hyU, hUs] at this
    omega
  have hn5 : (Vx S m c).card ≤ 5 := by omega
  -- weak / normal split of `X ∩ D`
  set Tw := (NA S m c).filter
    (fun z => ∃ x ∈ A0 S m c, ∃ y ∈ A0 S m c, z = x + y ∧ dep m c x + dep m c y + 1 = qq m c)
    with hTw
  set Nn := (NA S m c).filter
    (fun z => ¬ ∃ x ∈ A0 S m c, ∃ y ∈ A0 S m c, z = x + y ∧ dep m c x + dep m c y + 1 = qq m c)
    with hNn
  have hsplit : Tw.card + Nn.card = (NA S m c).card :=
    Finset.card_filter_add_card_filter_not _
  have hTwr : Tw.card ≤ rho m c := by
    apply card_weak_le H
    intro z hz
    rw [hTw, Finset.mem_filter] at hz
    obtain ⟨hzN, x, hx, y, hy, rfl, hw⟩ := hz
    exact ⟨x, hx, y, hy, rfl, NA_sub hzN, hw⟩
  -- every normal weight is a normal pair inside `U`
  have hnorm : ∀ z ∈ Nn, ∃ x ∈ ({x1, x2, x3, x4} : Finset ℕ), ∃ y ∈ ({x1, x2, x3, x4} : Finset ℕ),
      z = x + y ∧ qq m c ≤ dep m c x + dep m c y := by
    intro z hz
    rw [hNn, Finset.mem_filter] at hz
    obtain ⟨hzN, hnw⟩ := hz
    obtain ⟨-, x, hx, y, hy, rfl⟩ := (mem_NA_iff H).1 hzN
    have hxy := NA_sub hzN
    have hb := edge_bound H hx hy hxy
    have hge : qq m c ≤ dep m c x + dep m c y := by
      by_contra hlt
      exact hnw ⟨x, hx, y, hy, rfl, by omega⟩
    have hxV := mem_Vx_of hx hy hxy
    have hyV := mem_Vx_of' hx hy hxy
    have hU1 : ∀ w ∈ ({x1, x2, x3, x4} : Finset ℕ),
        dep m c w + qq m c ≤ dep m c x1 + dep m c x2 + dep m c x3 + dep m c x4 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> omega
    by_cases hxU : x ∈ ({x1, x2, x3, x4} : Finset ℕ)
    · by_cases hyU : y ∈ ({x1, x2, x3, x4} : Finset ℕ)
      · exact ⟨x, hxU, y, hyU, rfl, hge⟩
      · have := hout y hyV hyU
        have := hU1 x hxU
        omega
    · have := hout x hxV hxU
      by_cases hyU : y ∈ ({x1, x2, x3, x4} : Finset ℕ)
      · have := hU1 y hyU
        omega
      · by_cases hxy' : x = y
        · subst hxy'
          omega
        · -- two vertices outside `U`: `n ≥ 6`
          have hsub : insert x (insert y ({x1, x2, x3, x4} : Finset ℕ)) ⊆ Vx S m c := by
            intro u hu
            rw [Finset.mem_insert, Finset.mem_insert] at hu
            rcases hu with rfl | rfl | hu
            · exact hxV
            · exact hyV
            · exact hUV hu
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert]; tauto),
            Finset.card_insert_of_notMem hyU, hUc] at hc
          omega
  have hNn := N_cover Nn (dep m c) hnorm
  obtain ⟨hN6, hN4, hN3, hNl⟩ := N_bounds _ _ _ _ _ _ hNn b12 b34 (by omega) d1 d2 d3 d4 hq
  -- decomposable vertices, primitive vertices and the size of `Img2`
  have hdv : ∀ u ∈ Vx S m c, u ∈ NA S m c →
      (NA S m c).card ≤ Nat.choose (Vx S m c).card 2 + 1 := fun u hu huN => card_NA_dv H hu huN
  have hVP : (∀ u ∈ Vx S m c, u ∉ NA S m c) → (Vx S m c).card + 1 ≤ S.embeddingDim :=
    fun h => e_ge H (Vx S m c) (fun u hu => ⟨Vx_sub hu, h u hu⟩)
  have hImg : (NA S m c).card ≤ Nat.choose ((Vx S m c).card + 1) 2 :=
    (Finset.card_le_card (NA_sub_Img2 H)).trans (card_Img2 _)
  -- with `n = 4` and `a = 10` all four loops are edges
  have hloops : (Vx S m c).card = 4 → (NA S m c).card = 10 →
      qq m c ≤ 2 * dep m c x1 + 1 ∧ qq m c ≤ 2 * dep m c x2 + 1 ∧
        qq m c ≤ 2 * dep m c x3 + 1 ∧ qq m c ≤ 2 * dep m c x4 + 1 := by
    intro hn4 ha10
    have hVU : ({x1, x2, x3, x4} : Finset ℕ) = Vx S m c :=
      Finset.eq_of_subset_of_card_le hUV (by omega)
    have hsub : NA S m c ⊆ Img2 ({x1, x2, x3, x4} : Finset ℕ) := by
      rw [hVU]
      exact NA_sub_Img2 H
    have hc := card_Img2 ({x1, x2, x3, x4} : Finset ℕ)
    rw [hUc] at hc
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      have : Nat.choose (4 + 1) 2 = 10 := by decide
      omega)
    have hl : ∀ w ∈ ({x1, x2, x3, x4} : Finset ℕ), qq m c ≤ 2 * dep m c w + 1 := by
      intro w hw
      have hwA := Vx_sub (hUV hw)
      have hww : w + w ∈ A0 S m c := by
        apply NA_sub
        rw [heq]
        exact add_mem_Img2 hw hw
      have := edge_bound H hwA hwA hww
      omega
    exact ⟨hl x1 (by simp), hl x2 (by simp), hl x3 (by simp), hl x4 (by simp)⟩
  have c42 : Nat.choose 4 2 = 6 := by decide
  have c52 : Nat.choose 5 2 = 10 := by decide
  have c62 : Nat.choose 6 2 = 15 := by decide
  -- the case analysis
  obtain ⟨r, hr⟩ : ∃ r, (NA S m c).card + r = 2 * S.embeddingDim := ⟨_, Nat.add_sub_of_le hA2⟩
  have hρN : (NA S m c).card ≤ rho m c + Nn.card := by omega
  rcases (show 2 * qq m c ≤ ∑ x ∈ A0 S m c, dep m c x + 1 ∨
      ∑ x ∈ A0 S m c, dep m c x + 2 = 2 * qq m c by omega) with hτ1 | hτ2
  · -- τ = 2q − 1
    by_cases hgood : 1 ≤ r ∨ 6 ≤ S.embeddingDim
    · apply arith_W1 _ _ _ _ _ Nn.card r (by omega) hr hρN hτ1
      rcases hgood with hr1 | he6
      · have : 3 * 1 ≤ (qq m c - 1) * r := Nat.mul_le_mul (by omega) hr1
        omega
      · omega
    · push Not at hgood
      have hr0 : r = 0 := by omega
      rcases (show (Vx S m c).card = 4 ∨ (Vx S m c).card = 5 by omega) with hn4 | hn5'
      · -- n = 4
        by_cases hD : ∃ u ∈ Vx S m c, u ∈ NA S m c
        · obtain ⟨u, hu, huN⟩ := hD
          have := hdv u hu huN
          rw [hn4, c42] at this
          -- a ≤ 7 forces e = 4 impossible with r = 0 and e ≥ 4, so e = ... contradiction
          omega
        · push Not at hD
          have he5 := hVP hD
          have ha10 : (NA S m c).card = 10 := by
            rw [hn4, c52] at hImg
            omega
          obtain ⟨l1, l2, l3, l4⟩ := hloops hn4 ha10
          apply arith_W1 _ _ _ _ _ Nn.card r (by omega) hr hρN hτ1
          have hN : Nn.card ≤ 4 := hNl l1 l2 l3 l4
          rw [hr0, Nat.mul_zero]
          omega
      · -- n = 5: the four depths sum to 2q − 2
        have hs : dep m c x1 + dep m c x2 + dep m c x3 + dep m c x4 + 2 ≤ 2 * qq m c := by omega
        have := hN4 hs
        apply arith_W1 _ _ _ _ _ Nn.card r (by omega) hr hρN hτ1
        rw [hr0, Nat.mul_zero]
        omega
  · -- τ = 2q − 2: n = 4 and the four depths sum to 2q − 2
    have hs : dep m c x1 + dep m c x2 + dep m c x3 + dep m c x4 + 2 ≤ 2 * qq m c := by omega
    have hn4 : (Vx S m c).card = 4 := by omega
    have hN := hN4 hs
    rcases (show 2 ≤ r ∨ r = 1 ∨ r = 0 by omega) with hr2 | hr1 | hr0
    · apply arith_W2 _ _ _ _ _ Nn.card r (by omega) hr hρN (by omega)
      have : 3 * 2 ≤ (qq m c - 1) * r := Nat.mul_le_mul (by omega) hr2
      omega
    · apply arith_W2 _ _ _ _ _ Nn.card r (by omega) hr hρN (by omega)
      rw [hr1, Nat.mul_one]
      rcases (show qq m c = 4 ∨ 5 ≤ qq m c by omega) with hq4 | hq5
      · have := hN3 hs hq4
        omega
      · omega
    · -- a = 2e ≥ 8: no decomposable vertex, so e ≥ 5, a = 10, every depth is (q − 1)/2
      have hnD : ∀ u ∈ Vx S m c, u ∉ NA S m c := by
        intro u hu huN
        have := hdv u hu huN
        rw [hn4, c42] at this
        omega
      have he5 := hVP hnD
      have ha10 : (NA S m c).card = 10 := by
        rw [hn4, c52] at hImg
        omega
      obtain ⟨l1, l2, l3, l4⟩ := hloops hn4 ha10
      have hVU : ({x1, x2, x3, x4} : Finset ℕ) = Vx S m c :=
        Finset.eq_of_subset_of_card_le hUV (by omega)
      have hall : ∀ u ∈ Vx S m c, 2 * dep m c u + 1 = qq m c := by
        intro u hu
        rw [← hVU] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> omega
      exact W_of_rho _ _ _ _ _ (card_le_rho_of_exact H hall) hA2 (by omega)

end EliahouH2

namespace EliahouH2

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- Two vertices of depth exactly `(q − 1)/2`, both loopy and adjacent: three weak weights, `ρ ≥ 3`. -/
lemma rho_ge3 (H : Setup S m c) {u v : ℕ} (hu : u ∈ A0 S m c) (hv : v ∈ A0 S m c) (huv : u ≠ v)
    (huu : u + u ∈ A0 S m c) (hvv : v + v ∈ A0 S m c) (huv' : u + v ∈ A0 S m c)
    (eu : 2 * dep m c u + 1 = qq m c) (ev : 2 * dep m c v + 1 = qq m c) : 3 ≤ rho m c := by
  have := card_weak_le H ({u + u, v + v, u + v} : Finset ℕ) (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨u, hu, u, hu, rfl, huu, by omega⟩
    · exact ⟨v, hv, v, hv, rfl, hvv, by omega⟩
    · exact ⟨u, hu, v, hv, rfl, huv', by omega⟩)
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_pair (by omega)] at this
  exact this

/-- All true edges inside the triangle `{x1, x2, x3}` (Eliahou's `k = 3` with a triangle). -/
theorem case_tri (H : Setup S m c) (hq : 4 ≤ qq m c) (he4 : 4 ≤ S.embeddingDim)
    (hA : S.embeddingDim + 1 ≤ (NA S m c).card) (hA2 : (NA S m c).card ≤ 2 * S.embeddingDim)
    (hτ : ∑ x ∈ A0 S m c, dep m c x + 1 ≤ 2 * qq m c)
    {x1 x2 x3 : ℕ} (h1 : x1 ∈ A0 S m c) (h2 : x2 ∈ A0 S m c) (h3 : x3 ∈ A0 S m c)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (e12 : x1 + x2 ∈ A0 S m c) (e13 : x1 + x3 ∈ A0 S m c) (e23 : x2 + x3 ∈ A0 S m c)
    (htri : ∀ u ∈ A0 S m c, ∀ v ∈ A0 S m c, u ≠ v → u + v ∈ A0 S m c →
      (u = x1 ∨ u = x2 ∨ u = x3) ∧ (v = x1 ∨ v = x2 ∨ v = x3)) :
    qq m c * (NA S m c).card ≤ S.embeddingDim * ∑ x ∈ A0 S m c, dep m c x + rho m c := by
  have v1 := mem_Vx_of h1 h2 e12
  have v2 := mem_Vx_of' h1 h2 e12
  have v3 := mem_Vx_of' h1 h3 e13
  have b12 := edge_bound H h1 h2 e12
  have b13 := edge_bound H h1 h3 e13
  have b23 := edge_bound H h2 h3 e23
  have hn1 : x1 ∉ ({x2, x3} : Finset ℕ) := by simp [h12, h13]
  have hUV : ({x1, x2, x3} : Finset ℕ) ⊆ Vx S m c := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hUc : ({x1, x2, x3} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem hn1, Finset.card_pair h23]
  have hUs : ∑ u ∈ ({x1, x2, x3} : Finset ℕ), dep m c u =
      dep m c x1 + dep m c x2 + dep m c x3 := by
    rw [Finset.sum_insert hn1, Finset.sum_pair h23]
    ring
  have hτU := tau_ge _ (Vx S m c) hUV Vx_sub (fun w hw => Vx_dep H hw)
  rw [hUs, hUc] at hτU
  have heτ : 4 * ∑ x ∈ A0 S m c, dep m c x ≤
      S.embeddingDim * ∑ x ∈ A0 S m c, dep m c x := Nat.mul_le_mul_right _ he4
  -- vertices outside the triangle are loopy, and every weight is in `Img2 U` or a loop outside
  have hloopy : ∀ t ∈ Vx S m c, t ∉ ({x1, x2, x3} : Finset ℕ) → t + t ∈ A0 S m c := by
    intro t ht htU
    obtain ⟨htA, w, hw, htw⟩ := mem_Vx.1 ht
    by_cases htw' : t = w
    · rw [← htw'] at htw
      exact htw
    · exfalso
      apply htU
      have := (htri t htA w hw htw' htw).1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
  have hNsub : NA S m c ⊆ Img2 ({x1, x2, x3} : Finset ℕ) ∪
      ((Vx S m c).filter (· ∉ ({x1, x2, x3} : Finset ℕ))).image (fun t => t + t) := by
    intro z hz
    obtain ⟨-, u, hu, v, hv, rfl⟩ := (mem_NA_iff H).1 hz
    have huv := NA_sub hz
    rw [Finset.mem_union]
    by_cases he : u = v
    · by_cases huU : u ∈ ({x1, x2, x3} : Finset ℕ)
      · left
        rw [← he]
        exact add_mem_Img2 huU huU
      · right
        rw [Finset.mem_image]
        exact ⟨u, Finset.mem_filter.2 ⟨mem_Vx_of hu hv huv, huU⟩, by rw [he]⟩
    · left
      obtain ⟨hu', hv'⟩ := htri u hu v hv he huv
      apply add_mem_Img2 <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> assumption
  -- at most one vertex outside the triangle
  have hout : ∀ t ∈ Vx S m c, t ∉ ({x1, x2, x3} : Finset ℕ) →
      dep m c x1 + dep m c x2 + dep m c x3 + dep m c t ≤ ∑ x ∈ A0 S m c, dep m c x ∧
        qq m c ≤ 2 * dep m c t + 1 := by
    intro t ht htU
    have hsub : insert t ({x1, x2, x3} : Finset ℕ) ⊆ Vx S m c := by
      intro u hu
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact ht
      · exact hUV hu
    have := tau_ge _ (Vx S m c) hsub Vx_sub (fun w hw => Vx_dep H hw)
    rw [Finset.sum_insert htU, hUs] at this
    have htA := Vx_sub ht
    have := edge_bound H htA htA (hloopy t ht htU)
    exact ⟨by omega, by omega⟩
  have hO1 : ((Vx S m c).filter (· ∉ ({x1, x2, x3} : Finset ℕ))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t ht s hs
    rw [Finset.mem_filter] at ht hs
    by_contra hts
    have hsub : insert t (insert s ({x1, x2, x3} : Finset ℕ)) ⊆ Vx S m c := by
      intro u hu
      rw [Finset.mem_insert, Finset.mem_insert] at hu
      rcases hu with rfl | rfl | hu
      · exact ht.1
      · exact hs.1
      · exact hUV hu
    have hts' : t ∉ insert s ({x1, x2, x3} : Finset ℕ) := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hts h
      · exact ht.2 h
    have := tau_ge _ (Vx S m c) hsub Vx_sub (fun w hw => Vx_dep H hw)
    rw [Finset.sum_insert hts', Finset.sum_insert hs.2, hUs] at this
    have et := (hout t ht.1 ht.2).2
    have es := (hout s hs.1 hs.2).2
    omega
  have hc6 := card_Img2 ({x1, x2, x3} : Finset ℕ)
  rw [hUc] at hc6
  have c42 : Nat.choose (3 + 1) 2 = 6 := by decide
  rw [c42] at hc6
  rcases Nat.eq_zero_or_pos ((Vx S m c).filter (· ∉ ({x1, x2, x3} : Finset ℕ))).card with h0 | hpos
  · -- `V = {x1, x2, x3}`: `a ≤ 6`
    rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.image_empty, Finset.union_empty] at hNsub
    have ha6 := (Finset.card_le_card hNsub).trans hc6
    rcases (show (NA S m c).card = 5 ∨ (NA S m c).card = 6 by omega) with ha | ha
    · have he : S.embeddingDim = 4 := by omega
      rw [ha, he]
      rcases (show dep m c x1 + dep m c x2 + 1 = qq m c ∨ qq m c ≤ dep m c x1 + dep m c x2 by omega)
        with hw | hw
      · have := rho_pos_of_weak H h1 h2 e12 hw
        rcases (show qq m c = 4 ∨ 5 ≤ qq m c by omega) with hq4 | hq5
        · rw [hq4]
          omega
        · omega
      · omega
    · -- `a = 6`: all three loops are edges
      have heq := Finset.eq_of_subset_of_card_le hNsub (by omega)
      have hll : ∀ w ∈ ({x1, x2, x3} : Finset ℕ), w + w ∈ A0 S m c := fun w hw => by
        apply NA_sub
        rw [heq]
        exact add_mem_Img2 hw hw
      have l1 := hll x1 (by simp)
      have l2 := hll x2 (by simp)
      have l3 := hll x3 (by simp)
      have k1 := edge_bound H h1 h1 l1
      have k2 := edge_bound H h2 h2 l2
      have k3 := edge_bound H h3 h3 l3
      rw [ha]
      rcases (show S.embeddingDim = 4 ∨ S.embeddingDim = 5 by omega) with he | he
      · rw [he]
        by_cases f1 : 2 * dep m c x1 + 1 = qq m c <;> by_cases f2 : 2 * dep m c x2 + 1 = qq m c <;>
          by_cases f3 : 2 * dep m c x3 + 1 = qq m c
        · have hV : Vx S m c = ({x1, x2, x3} : Finset ℕ) := by
            apply Finset.Subset.antisymm _ hUV
            intro u hu
            by_contra huU
            have : u ∈ (Vx S m c).filter (· ∉ ({x1, x2, x3} : Finset ℕ)) :=
              Finset.mem_filter.2 ⟨hu, huU⟩
            rw [h0] at this
            simp at this
          have := card_le_rho_of_exact H (fun u hu => by
            rw [hV] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption)
          omega
        · have := rho_ge3 H h1 h2 h12 l1 l2 e12 f1 f2
          omega
        · have := rho_ge3 H h1 h3 h13 l1 l3 e13 f1 f3
          omega
        · omega
        · have := rho_ge3 H h2 h3 h23 l2 l3 e23 f2 f3
          omega
        · omega
        · omega
        · omega
      · rw [he]
        rcases (show qq m c = 4 ∨ 5 ≤ qq m c by omega) with hq4 | hq5
        · rw [hq4]
          omega
        · omega
  · -- one loopy vertex `t` outside the triangle: `τ ≥ 2q − 2`, `a ≤ 7`
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at ht
    obtain ⟨hts, htt⟩ := hout t ht.1 ht.2
    have hc7 : (NA S m c).card ≤ 7 := by
      have := (Finset.card_le_card hNsub).trans (Finset.card_union_le _ _)
      have := (Finset.card_image_le (s := (Vx S m c).filter (· ∉ ({x1, x2, x3} : Finset ℕ)))
        (f := fun t => t + t))
      omega
    rcases (show 2 * qq m c ≤ ∑ x ∈ A0 S m c, dep m c x + 1 ∨
        ∑ x ∈ A0 S m c, dep m c x + 2 = 2 * qq m c by omega) with hτ1 | hτ2
    · have : qq m c * (NA S m c).card ≤ qq m c * 7 := Nat.mul_le_mul_left _ hc7
      omega
    · -- tight: every depth is (q − 1)/2, every edge weak
      have hall : ∀ u ∈ Vx S m c, 2 * dep m c u + 1 = qq m c := by
        intro u hu
        by_cases huU : u ∈ ({x1, x2, x3} : Finset ℕ)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at huU
          rcases huU with rfl | rfl | rfl <;> omega
        · have hut : u = t := by
            have := Finset.card_le_one.1 hO1 u (Finset.mem_filter.2 ⟨hu, huU⟩) t
              (Finset.mem_filter.2 ht)
            exact this
          rw [hut]
          omega
      exact W_of_rho _ _ _ _ _ (card_le_rho_of_exact H hall) hA2 (by omega)

end EliahouH2

namespace EliahouH2

open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf

open scoped Classical

variable {S : AddSubmonoid ℕ} {m c : ℕ}

/-- The core of Eliahou's theorem in the case `τ(X) ≤ 2q − 1`. -/
theorem core (H : Setup S m c) (hq : 4 ≤ qq m c) (he4 : 4 ≤ S.embeddingDim)
    (hA : S.embeddingDim + 1 ≤ (NA S m c).card) (hA2 : (NA S m c).card ≤ 2 * S.embeddingDim)
    (hτ : ∑ x ∈ A0 S m c, dep m c x + 1 ≤ 2 * qq m c) :
    qq m c * (NA S m c).card ≤ S.embeddingDim * ∑ x ∈ A0 S m c, dep m c x + rho m c := by
  obtain ⟨u0, hu0, v0, hv0, huv0, he0⟩ := exists_TE H hq (by omega) hτ
  by_cases hTT : ∃ x1 ∈ A0 S m c, ∃ x2 ∈ A0 S m c, ∃ x3 ∈ A0 S m c, ∃ x4 ∈ A0 S m c,
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x2 ≠ x3 ∧ x2 ≠ x4 ∧ x3 ≠ x4 ∧
        x1 + x2 ∈ A0 S m c ∧ x3 + x4 ∈ A0 S m c
  · obtain ⟨x1, h1, x2, h2, x3, h3, x4, h4, h12, h13, h14, h23, h24, h34, e12, e34⟩ := hTT
    exact case_TT H hq he4 hA hA2 hτ h1 h2 h3 h4 h12 h13 h14 h23 h24 h34 e12 e34
  have hnoTT : ∀ x1 ∈ A0 S m c, ∀ x2 ∈ A0 S m c, ∀ x3 ∈ A0 S m c, ∀ x4 ∈ A0 S m c,
      x1 ≠ x2 → x3 ≠ x4 → x1 + x2 ∈ A0 S m c → x3 + x4 ∈ A0 S m c →
        x1 = x3 ∨ x1 = x4 ∨ x2 = x3 ∨ x2 = x4 := by
    intro x1 h1 x2 h2 x3 h3 x4 h4 h12 h34 e12 e34
    by_contra hc
    push Not at hc
    exact hTT ⟨x1, h1, x2, h2, x3, h3, x4, h4, h12, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h34, e12, e34⟩
  by_cases hg0 : GStar S m c u0
  · exact case_gstar H hq he4 hA hA2 hτ hu0 hg0
  by_cases hg1 : GStar S m c v0
  · exact case_gstar H hq he4 hA hA2 hτ hv0 hg1
  -- neither endpoint is a hub: the true edges form a triangle
  unfold GStar at hg0 hg1
  push Not at hg0 hg1
  obtain ⟨p, hp, r, hr, hpr, hpu, hru, hpr'⟩ := hg0
  obtain ⟨w, hw, hvw, hwu, hwv⟩ : ∃ w ∈ A0 S m c, v0 + w ∈ A0 S m c ∧ w ≠ u0 ∧ w ≠ v0 := by
    rcases hnoTT u0 hu0 v0 hv0 p hp r hr huv0 hpr' he0 hpr with h | h | h | h
    · exact absurd h.symm hpu
    · exact absurd h.symm hru
    · refine ⟨r, hr, ?_, hru, ?_⟩
      · rw [h]
        exact hpr
      · rw [h]
        exact hpr'.symm
    · refine ⟨p, hp, ?_, hpu, ?_⟩
      · rw [h, Nat.add_comm]
        exact hpr
      · rw [h]
        exact hpr'
  obtain ⟨p', hp', r', hr', hpr2, hpv, hrv, hpr2'⟩ := hg1
  have k1 := hnoTT u0 hu0 v0 hv0 p' hp' r' hr' huv0 hpr2' he0 hpr2
  have k2 := hnoTT v0 hv0 w hw p' hp' r' hr' hwv.symm hpr2' hvw hpr2
  have huw : u0 + w ∈ A0 S m c := by
    rcases (show (p' = u0 ∧ r' = w) ∨ (p' = w ∧ r' = u0) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact hpr2
    · rw [← h1, ← h2, Nat.add_comm]
      exact hpr2
  apply case_tri H hq he4 hA hA2 hτ hu0 hv0 hw huv0 hwu.symm hwv.symm he0 huw hvw
  intro u hu v hv huv' he'
  have t1 := hnoTT u hu v hv u0 hu0 v0 hv0 huv' huv0 he' he0
  have t2 := hnoTT u hu v hv v0 hv0 w hw huv' hwv.symm he' hvw
  have t3 := hnoTT u hu v hv u0 hu0 w hw huv' hwu.symm he' huw
  omega

/-- Eliahou (2020): Wilf's conjecture for `2 e < m ≤ 3 e`, here with `3 m < c`. -/
theorem eliahou (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (h3 : 3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor)
    (h2 : 2 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S})
    (h3e : sInf {x : ℕ | 0 < x ∧ x ∈ S} ≤ 3 * S.embeddingDim) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  rcases Nat.lt_or_ge S.embeddingDim 4 with hsmall | he4
  · exact WilfProof.main hS (by omega)
  set m := sInf {x : ℕ | 0 < x ∧ x ∈ S} with hm
  have hcpos : 0 < S.conductor := by omega
  have hcmem : ∀ y, S.conductor ≤ y → y ∈ S := fun y hy => hS.mem_of_conductor_le hy
  have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := ⟨S.conductor, hcpos, hcmem _ le_rfl⟩
  obtain ⟨hmpos, hmS⟩ : 0 < m ∧ m ∈ S := Nat.sInf_mem hne
  have H : Setup S m S.conductor :=
    ⟨hmpos, hmS, fun x hx hxS => Nat.sInf_le ⟨hx, hxS⟩, hcpos, hcmem⟩
  have hNA := card_NA H
  have hq : 4 ≤ qq m S.conductor := by
    unfold qq
    apply (Nat.le_div_iff_mul_le hmpos).2
    omega
  apply wilf_of_W H
  by_cases hτ : 2 * qq m S.conductor ≤ ∑ x ∈ A0 S m S.conductor, dep m S.conductor x
  · have h1 : (NA S m S.conductor).card ≤ 2 * S.embeddingDim := by omega
    calc qq m S.conductor * (NA S m S.conductor).card
        ≤ qq m S.conductor * (2 * S.embeddingDim) := Nat.mul_le_mul_left _ h1
      _ = S.embeddingDim * (2 * qq m S.conductor) := by ring
      _ ≤ S.embeddingDim * ∑ x ∈ A0 S m S.conductor, dep m S.conductor x :=
          Nat.mul_le_mul_left _ hτ
      _ ≤ _ := Nat.le_add_right _ _
  · exact core H hq he4 (by omega) (by omega) (by omega)

end EliahouH2

namespace WilfPairs
open AddSubmonoid WilfNumericalSemigroupConjecture SammartanoWilf EliahouWilf EliahouH2 Finset
open scoped Classical
variable {S : AddSubmonoid ℕ} {m c : ℕ}

noncomputable def edges (S : AddSubmonoid ℕ) (m c : ℕ) :=
  ((Vx S m c) ×ˢ (Vx S m c)).filter fun p => p.1 + p.2 ∈ A0 S m c

lemma edges_lower (H : Setup S m c) :
    2 * (NA S m c).card ≤ (edges S m c).card + (Vx S m c).card := by
  let E := edges S m c
  let D := Vx S m c
  let X := NA S m c
  let f : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  let l : ℕ → ℕ := fun x => x + x
  calc
    2 * X.card = ∑ z ∈ X, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ z ∈ X, ((E.filter fun p => f p = z).card +
        (D.filter fun x => l x = z).card) := by
      apply sum_le_sum
      intro z hz
      obtain ⟨x,y,hx,hy,rfl⟩ := NA_decomp H hz
      have hs := NA_sub hz
      have ux := mem_Vx_of hx hy hs
      have uy := mem_Vx_of' hx hy hs
      have hxy : (x,y) ∈ E.filter (fun p => f p = x + y) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ux, uy⟩, hs⟩, rfl⟩
      by_cases h : x = y
      · have hxx : x ∈ D.filter (fun a => l a = x + y) :=
          mem_filter.mpr ⟨ux, congrArg (x + ·) h⟩
        exact le_trans (by decide : 2 ≤ 1 + 1)
          (Nat.add_le_add (card_pos.mpr ⟨_, hxy⟩) (card_pos.mpr ⟨_, hxx⟩))
      · have hyx : (y,x) ∈ E.filter (fun p => f p = x + y) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨uy, ux⟩,
            show y + x ∈ A0 S m c by rwa [add_comm]⟩, add_comm y x⟩
        exact le_trans (one_lt_card.mpr ⟨_, hxy, _, hyx, fun e => h (congrArg Prod.fst e)⟩)
          (Nat.le_add_right _ _)
    _ ≤ E.card + D.card := by
      rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter E X f,
        sum_card_fiberwise_eq_card_filter D X l]
      exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)

lemma double_sum_bound (D : Finset ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ D ×ˢ D, (f p.1 + f p.2) = 2 * D.card * ∑ x ∈ D, f x := by
  rw [sum_product]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
  ring

lemma edges_upper (H : Setup S m c) :
    (qq m c - 3) * (edges S m c).card ≤
      2 * (Vx S m c).card * ∑ x ∈ Vx S m c, (dep m c x - 1) := by
  let f x := dep m c x - 1
  let D := Vx S m c
  calc
    _ = ∑ _p ∈ edges S m c, (qq m c - 3) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ edges S m c, (f p.1 + f p.2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp, hxy⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      have := edge_bound H (Vx_sub hx) (Vx_sub hy) hxy
      unfold f
      omega
    _ ≤ ∑ p ∈ D ×ˢ D, (f p.1 + f p.2) := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := double_sum_bound D f

lemma ap_sum (H : Setup S m c) :
    (∑ x ∈ apSet S m c, x) + (∑ x ∈ apSet S m c, dep m c x) * m =
    m * c + ∑ r ∈ range m, r := by
  let A := apSet S m c
  let f x := x + dep m c x * m - c
  have hf (x) (hx : x ∈ A) := dep_spec (c := c) H.mpos (((mem_apSet H).mp hx).lt H)
  have hi : Set.InjOn f A := by
    intro x hx y hy h
    apply ap_eq_of_mod_eq H ((mem_apSet H).mp hx) ((mem_apSet H).mp hy)
    have h1 := hf x hx
    have h2 := hf y hy
    unfold f at h
    have e : x + dep m c x * m = y + dep m c y * m := by omega
    simpa only [Nat.add_mul_mod_self_right] using congrArg (· % m) e
  have him : A.image f = range m := by
    apply eq_of_subset_of_card_le
    · intro i hi'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
      rw [mem_range]
      have := hf x hx
      unfold f
      omega
    · rw [card_image_of_injOn hi, card_range, show A.card = m from card_apSet H]
  rw [sum_mul, ← sum_add_distrib, ← him, sum_image hi]
  calc
    _ = ∑ x ∈ A, (c + f x) := by
      apply sum_congr rfl
      intro x hx
      have := hf x hx
      unfold f
      omega
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, show A.card = m from card_apSet H]

/- Count all arithmetic progressions of a given step ending at x.
   Every factorization contributes at most this many copies of the step.
   This avoids having to choose compatible factorizations. -/
def stepGap (g y x : ℕ) : Prop := ∃ k : ℕ, y + (k + 1) * g = x

noncomputable def bases (A : Finset ℕ) (g x : ℕ) :=
  A.filter fun y => stepGap g y x

lemma ap_summand (H : Setup S m c) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a + b ∈ apSet S m c) : a ∈ apSet S m c := by
  apply (mem_apSet H).mpr
  refine ⟨ha, ?_⟩
  rintro ⟨hle,hs⟩
  apply ((mem_apSet H).mp hab).2
  exact ⟨by omega, by rw [show a + b - m = a - m + b by omega]; exact S.add_mem hs hb⟩

lemma first_atom (H : Setup S m c) {x : ℕ} (hx : x ∈ A0 S m c) :
    ∃ b ∈ (Gf S m c).erase m, ∃ y ∈ apSet S m c, x = y + b := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases ha : x ∈ (Gf S m c).erase m
    · exact ⟨x, ha, 0, (mem_apSet H).mpr (isAp_zero H), (zero_add x).symm⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := NA_decomp H (mem_sdiff.mpr ⟨hx, ha⟩)
    have := A0_gt H hv
    obtain ⟨b,hb,y,hy,rfl⟩ := ih u (by omega) hu
    have hsum : y + v + b ∈ apSet S m c := by
      rw [add_right_comm]
      exact mem_of_mem_erase hx
    exact ⟨b,hb,y+v,ap_summand H (S.add_mem ((mem_apSet H).mp hy).1 (A0_mem H hv))
      (A0_mem H (Gf_erase_sub H hb)) hsum, add_right_comm y b v⟩

lemma bases_more (H : Setup S m c) {x b g : ℕ} (hx : x ∈ apSet S m c)
    (hb : b ∈ A0 S m c) (hg : g ∈ A0 S m c) (hxb : x + b ∈ apSet S m c) :
    (bases (apSet S m c) g x).card * g + (if b = g then b else 0) ≤
      (bases (apSet S m c) g (x+b)).card * g := by
  let A := apSet S m c
  split
  next he =>
    subst g
    have hpos := A0_gt H hb
    have hx' : x ∉ bases A b x := by
      intro hx'
      obtain ⟨k,hk⟩ := (mem_filter.mp hx').2
      rw [Nat.succ_mul] at hk
      omega
    have hsub : insert x (bases A b x) ⊆ bases A b (x+b) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact mem_filter.mpr ⟨hx, 0, by simp⟩
      obtain ⟨hy',k,hk⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hy', k+1, by rw [Nat.succ_mul (k+1), ← add_assoc, hk]⟩
    have hh := card_le_card hsub
    rw [card_insert_of_notMem hx'] at hh
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right b hh
  next _ =>
    rw [add_zero]
    apply Nat.mul_le_mul_right
    apply card_le_card_of_injOn (fun y => y + b)
    · intro y hy
      obtain ⟨hy',k,hk⟩ := mem_filter.mp hy
      have h : y + b + (k+1)*g = x+b := by rw [add_right_comm, hk]
      exact mem_filter.mpr ⟨ap_summand H (S.add_mem ((mem_apSet H).mp hy').1 (A0_mem H hb))
        (mul_mem' (A0_mem H hg) _) (h.symm ▸ hxb), k, h⟩
    · intro y _ z _ e
      exact Nat.add_right_cancel e

lemma cost (H : Setup S m c) {x : ℕ} (hx : x ∈ apSet S m c) :
    x ≤ ∑ g ∈ (Gf S m c).erase m, (bases (apSet S m c) g x).card * g := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx0 : x = 0
    · subst x; exact Nat.zero_le _
    obtain ⟨b,hb,y,hy,rfl⟩ := first_atom H (mem_erase.mpr ⟨hx0,hx⟩)
    have hba := Gf_erase_sub H hb
    have := A0_gt H hba
    let G := (Gf S m c).erase m
    have he : (∑ g ∈ G, if b = g then b else 0) = b := by simp [G, hb]
    calc
      _ ≤ (∑ g ∈ G, (bases (apSet S m c) g y).card * g) + b :=
        Nat.add_le_add_right (ih y (by omega) hy) _
      _ = ∑ g ∈ G, ((bases (apSet S m c) g y).card * g + (if b = g then b else 0)) :=
        by rw [sum_add_distrib, he]
      _ ≤ _ := sum_le_sum fun g hg => bases_more H hy hba (Gf_erase_sub H hg) hx

lemma progressions (H : Setup S m c) {g y : ℕ} (hg : g ∈ A0 S m c)
    (hy : y ∈ apSet S m c) :
    ((apSet S m c).filter fun x => stepGap g y x).card * g ≤
      if y + g ∈ A0 S m c then c+m-1-y else 0 := by
  have hpos := A0_gt H hg
  split
  next _ =>
    have hsub : ((apSet S m c).filter fun x => stepGap g y x) ⊆
        (range ((c+m-1-y)/g)).image (fun k => y+(k+1)*g) := by
      intro x hx
      obtain ⟨hx,k,hk⟩ := mem_filter.mp hx
      have := ((mem_apSet H).mp hx).lt H
      refine mem_image.mpr ⟨k,mem_range.mpr ?_,hk⟩
      exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by change (k + 1) * g ≤ c + m - 1 - y; omega)
    have hh := (card_le_card hsub).trans card_image_le
    rw [card_range] at hh
    exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mp hh
  next hn =>
    have hnone : ((apSet S m c).filter fun x => stepGap g y x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,k,hk⟩ := mem_filter.mp hx
      apply hn
      apply mem_erase.mpr
      refine ⟨by omega, ap_summand H
        (S.add_mem ((mem_apSet H).mp hy).1 (A0_mem H hg)) (mul_mem' (A0_mem H hg) k) ?_⟩
      rw [Nat.succ_mul, add_comm (k*g), ← add_assoc] at hk
      rwa [hk]
    simp [hnone]

lemma count_bases (A : Finset ℕ) (g : ℕ) :
    (∑ x ∈ A, (bases A g x).card * g) =
      ∑ y ∈ A, (A.filter fun x => stepGap g y x).card * g := by
  simp only [bases, card_eq_sum_ones, sum_filter, sum_mul, ite_mul, zero_mul]
  exact sum_comm

lemma weight_bound (H : Setup S m c) :
    (∑ x ∈ apSet S m c, x) ≤ ∑ y ∈ apSet S m c, ∑ g ∈ (Gf S m c).erase m,
      if y + g ∈ A0 S m c then c+m-1-y else 0 := by
  refine (sum_le_sum fun x hx => cost H hx).trans ?_
  rw [sum_comm, sum_comm (s := apSet S m c)]
  apply sum_le_sum
  intro g hg
  rw [count_bases]
  exact sum_le_sum fun y hy => progressions H (Gf_erase_sub H hg) hy

lemma outside_zero (H : Setup S m c) {y : ℕ} (hy : y ∈ A0 S m c)
    (hn : y ∉ Vx S m c) :
    (∑ g ∈ (Gf S m c).erase m, if y + g ∈ A0 S m c then c+m-1-y else 0) = 0 := by
  apply sum_eq_zero
  intro g hg
  exact if_neg (fun h => hn (mem_Vx_of hy (Gf_erase_sub H hg) h))

lemma vertex_sum (H : Setup S m c) :
    (∑ x ∈ apSet S m c, x) ≤
    ((Gf S m c).erase m).card * (c+m-1) +
    (((Gf S m c).erase m).card * (∑ x ∈ Vx S m c, (dep m c x - 1)) * m +
      (edges S m c).card * (2*m)) := by
  let A := apSet S m c
  let G := (Gf S m c).erase m
  let V := Vx S m c
  let F := fun y g => if y + g ∈ A0 S m c then c+m-1-y else 0
  have h0 : 0 ∈ A := (mem_apSet H).mpr (isAp_zero H)
  have hm : (∑ g ∈ G, F 0 g) ≤ G.card * (c+m-1) := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro g _
    unfold F
    split <;> omega
  have hs : (∑ y ∈ V, ∑ g ∈ G, F y g) = ∑ y ∈ A.erase 0, ∑ g ∈ G, F y g :=
    sum_subset Vx_sub (fun _ hy hn => outside_zero H hy hn)
  have h1 : (∑ y ∈ V, ∑ _g ∈ G, (dep m c y - 1) * m) =
      G.card * (∑ y ∈ V, (dep m c y - 1)) * m := by
    simp only [sum_const, smul_eq_mul, ← mul_sum, ← sum_mul, mul_assoc]
  have h2 : (∑ y ∈ V, ∑ g ∈ G, if y + g ∈ A0 S m c then 2*m else 0) ≤
      (edges S m c).card * (2*m) := by
    let E := (V ×ˢ G).filter fun p => p.1 + p.2 ∈ A0 S m c
    have hsub : E ⊆ edges S m c := by
      rintro ⟨y,g⟩ hp
      obtain ⟨hp,hyg⟩ := mem_filter.mp hp
      obtain ⟨hy,hg⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨hy,mem_Vx_of' (Vx_sub hy) (Gf_erase_sub H hg) hyg⟩,hyg⟩
    calc
      _ = ∑ _p ∈ E, 2*m := by unfold E; rw [sum_filter, sum_product]
      _ = E.card * (2*m) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hsub)
  have h3 : (∑ y ∈ V, ∑ g ∈ G, F y g) ≤
      ∑ y ∈ V, ∑ g ∈ G, ((dep m c y - 1) * m + if y+g ∈ A0 S m c then 2*m else 0) := by
    refine sum_le_sum fun y hy => sum_le_sum fun g _ => ?_
    have hdep := Vx_dep H hy
    have hd := (A0_dep_spec H (Vx_sub hy)).1
    have he := Nat.sub_add_cancel hdep
    have hmul := congrArg (· * m) he
    rw [add_mul,one_mul] at hmul
    unfold F
    split <;> omega
  simp only [sum_add_distrib] at h3
  have h4 : (∑ y ∈ A, ∑ g ∈ G, F y g) =
      (∑ g ∈ G, F 0 g) + ∑ y ∈ V, ∑ g ∈ G, F y g := by
    rw [hs]
    exact (add_sum_erase A (fun y => ∑ g ∈ G, F y g) h0).symm
  refine (weight_bound H).trans ?_
  rw [h4]
  exact Nat.add_le_add hm (h3.trans (Nat.add_le_add h1.le h2))

lemma bench {m c e d t s n q R X K : ℕ}
    (he : d + 1 = e) (hm : 3*e < m) (hc : c ≤ q*m) (hn : q+t+s ≤ n)
    (hlo : X + n*m = m*c + K) (hk : K*2 = m*(m-1))
    (hup : X ≤ d*(c+m-1) + (d*s*m + R*(2*m))) (hbad : e*n < c) :
    d*t < 2*R := by
  subst e
  have hm0 : 0 < m := by omega
  have hh : d*m ≤ K := by
    have := Nat.mul_le_mul_left m (show 2*d ≤ m-1 by omega)
    nlinarith only [hk,this]
  have hh1 := Nat.mul_le_mul_left d (show c+m-1 ≤ q*m+m by omega)
  have hh2 := Nat.mul_le_mul_left (d*m) hn
  have hh3 := Nat.mul_lt_mul_of_pos_left hbad hm0
  by_contra! h
  have hh4 := Nat.mul_le_mul_left m h
  nlinarith only [hh,hh1,hh2,hh3,hh4,hlo,hup]

lemma totals (H : Setup S m S.conductor) :
    qq m S.conductor + (Vx S m S.conductor).card +
      (∑ x ∈ Vx S m S.conductor, (dep m S.conductor x - 1)) ≤ sporadicCount S := by
  rw [sporadic_eq H, add_assoc]
  apply Nat.add_le_add_left
  refine le_trans (b := ∑ x ∈ Vx S m S.conductor, dep m S.conductor x) ?_
    (sum_le_sum_of_subset Vx_sub)
  rw [card_eq_sum_ones, ← sum_add_distrib]
  exact sum_le_sum fun x hx => by have := Vx_dep H hx; omega

/- Write h = m - e, d = e - 1, t for the number of vertices,
   R for ordered edges and s for depth above one on those vertices. -/
lemma numeric {d e h t s q R : ℕ} (he : d+1=e) (he4 : 4 ≤ e) (hh : 2*e<h)
    (hbig : 4*h ≤ e*d) (hq : 4 ≤ q) (hbad : e*(t+s)<q*h)
    (hlo : 2*h ≤ R+t) (hsq : R ≤ t*t) (hup : (q-3)*R ≤ 2*t*s)
    (hbound : d*t < 2*R) : False := by
  have ht : 0 < t := by
    by_contra! hh'
    simp [show t = 0 by omega] at hsq
    omega
  have hq3 : 0 < q-3 := by omega
  have hqeq : q-3+3 = q := by omega
  have hd : d*(q-3) < 4*s := by
    apply (Nat.mul_lt_mul_left ht).mp
    nlinarith only [Nat.mul_lt_mul_of_pos_left hbound hq3, hup]
  have het : e*t < 3*h := by
    have h1 := Nat.mul_le_mul_right (q-3) hbig
    have h2 := Nat.mul_lt_mul_of_pos_left hd (show 0<e by omega)
    have h3 := congrArg (· * h) hqeq
    nlinarith only [h1,h2,h3,hbad]
  have hR : e*R + 2*t*(e*t) < 8*t*h := by
    have hs : e*s + (q-3)*(e*t) < (q-3)*(4*h) := by
      have h1 := Nat.mul_le_mul_left (q-4) het.le
      have h2 : q-4+1 = q-3 := by omega
      have h3 := congrArg (· * (e*t)) h2
      have h4 := congrArg (· * h) h2
      have h5 := congrArg (· * h) hqeq
      nlinarith only [h1,h3,h4,h5,hbad]
    apply (Nat.mul_lt_mul_left hq3).mp
    nlinarith only [Nat.mul_lt_mul_of_pos_left hs (show 0<2*t by omega),
      Nat.mul_le_mul_left e hup]
  have hmin : 4*h+e ≤ 2*(e*t) := by
    by_contra! hsmall
    have h1 : 2*t ≤ e := by
      apply (Nat.mul_le_mul_left_iff (show 0<e by omega)).mp
      nlinarith only [hsmall,hbig,congrArg (e * ·) he]
    have h2 := Nat.mul_le_mul_left (2*e*t) (show 2*(t+1) ≤ e+2 by omega)
    have h3 := Nat.mul_le_mul_right (e+2) hsmall.le
    have h4 := Nat.mul_le_mul_left (4*e) (show 2*h ≤ t*t+t by omega)
    have h5 := Nat.mul_le_mul_left (e+2) hh.le
    have h6 := Nat.mul_le_mul_right h he4
    nlinarith only [h2,h3,h4,h5,h6,hh,he4]
  have hconv : 8*h*(e*t) + e*(e*t) ≤ 2*(e*t)*(e*t) + 8*h*h + 2*e*h := by
    have hi := Nat.mul_le_mul_left (e*t-2*h) hmin
    have hx : e*t-2*h+2*h=e*t := by omega
    nlinarith only [hi,congrArg (· * h) hx,congrArg (· * e) hx,congrArg (· * (e*t)) hx]
  have hh1 := Nat.mul_le_mul_left (2*h) hbig
  have hh2 := Nat.mul_le_mul_left (e*e) hlo
  have hh3 := Nat.mul_lt_mul_of_pos_left hR (show 0<e by omega)
  have hh4 := congrArg (· * (e*h)) he
  nlinarith only [hconv,hh1,hh2,hh3,hh4]

lemma quadratic (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (h3 : 3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor)
    (he4 : 4 ≤ S.embeddingDim)
    (hlo : 3 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S})
    (hhi : 4 * sInf {x : ℕ | 0 < x ∧ x ∈ S} ≤ S.embeddingDim * (S.embeddingDim + 3)) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  set m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
  have hcpos : 0 < S.conductor := by omega
  have hcmem : ∀ y, S.conductor ≤ y → y ∈ S := fun y hy => hS.mem_of_conductor_le hy
  have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty := ⟨S.conductor, hcpos, hcmem _ le_rfl⟩
  obtain ⟨hmpos, hmS⟩ : 0 < m ∧ m ∈ S := Nat.sInf_mem hne
  have H : Setup S m S.conductor :=
    ⟨hmpos, hmS, fun x hx hxS => Nat.sInf_le ⟨hx, hxS⟩, hcpos, hcmem⟩
  let d := ((Gf S m S.conductor).erase m).card
  let a := (NA S m S.conductor).card
  let t := (Vx S m S.conductor).card
  let q := qq m S.conductor
  let s := ∑ x ∈ Vx S m S.conductor, (dep m S.conductor x - 1)
  have hcard : d+1 = S.embeddingDim := by
    rw [embeddingDim_eq H]
    exact card_erase_add_one (m_mem_Gf H)
  have ha : a + S.embeddingDim = m := card_NA H
  have hq : 4 ≤ q := by
    apply (Nat.le_div_iff_mul_le hmpos).2
    omega
  have hc : S.conductor ≤ q*m := c_le_qm hmpos
  have hsize : 4*a ≤ S.embeddingDim*d := by
    nlinarith only [ha, hhi, congrArg (S.embeddingDim * ·) hcard]
  by_contra! hbad
  have hn : q+t+s ≤ sporadicCount S := totals H
  have hs : S.embeddingDim * (t+s) < q*a := by
    nlinarith only [Nat.mul_le_mul_left S.embeddingDim hn, hbad, hc, congrArg (q * ·) ha]
  have ap := ap_sum H
  rw [← card_L H] at ap
  have hb := bench hcard hlo hc hn ap (sum_range_id_mul_two m) (vertex_sum H) hbad
  have hsub : (edges S m S.conductor).card ≤ t*t := by
    rw [show t*t = ((Vx S m S.conductor) ×ˢ (Vx S m S.conductor)).card by rw [card_product]]
    exact card_le_card (filter_subset _ _)
  exact numeric hcard he4 (by omega : 2*S.embeddingDim<a) hsize hq hs
    (edges_lower H) hsub (edges_upper H) hb

end WilfPairs

end OMA.P_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H1

open OMA.P_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro S hS m e hc he hm
  rcases le_or_gt m (2*e) with h | h
  · exact SammartanoWilf.sammartano S hS hc h
  rcases le_or_gt m (3*e) with h' | h'
  · exact EliahouH2.eliahou S hS hc h h'
  exact WilfPairs.quadratic S hS hc he h' (hm.resolve_left (not_le_of_gt h'))
