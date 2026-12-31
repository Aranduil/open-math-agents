import OMAStatements.S_arxiv_2412_17385_c2
import Mathlib

namespace OMA.EC
open OMA.S_arxiv_2412_17385_c2
open scoped Pointwise


section semi
variable {K : Type} [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E]

/-- A non-archimedean seminorm. -/
structure US (K : Type) [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E] (p : E → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  smul : ∀ (c : K) x, p (c • x) = ‖c‖ * p x
  add : ∀ x y, p (x + y) ≤ max (p x) (p y)

variable {p : E → ℝ}

lemma US.zero (h : US K p) : p 0 = 0 := by simpa using h.smul 0 0

lemma US.neg (h : US K p) (x : E) : p (-x) = p x := by simpa using h.smul (-1) x

lemma US.sub (h : US K p) (x y : E) : p (x - y) ≤ max (p x) (p y) := by
  rw [sub_eq_add_neg, ← h.neg y]; exact h.add _ _

lemma US.add_lt (h : US K p) {x y : E} {r : ℝ} (hx : p x < r) (hy : p y < r) : p (x + y) < r :=
  (h.add x y).trans_lt (max_lt hx hy)

lemma US.add_le (h : US K p) {x y : E} {r : ℝ} (hx : p x ≤ r) (hy : p y ≤ r) : p (x + y) ≤ r :=
  (h.add x y).trans (max_le hx hy)

lemma US.sum_lt (h : US K p) {ι : Type} (s : Finset ι) (f : ι → E) {r : ℝ} (hr : 0 < r) (hf : ∀ i ∈ s, p (f i) < r) :
    p (∑ i ∈ s, f i) < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [h.zero] using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact h.add_lt (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

lemma US.sum_le (h : US K p) {ι : Type} (s : Finset ι) (f : ι → E) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, p (f i) ≤ r) :
    p (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [h.zero] using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact h.add_le (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

/-- The quotient seminorm, as a function on the space. -/
noncomputable def Q (p : E → ℝ) (D : Submodule K E) (x : E) : ℝ := ⨅ d : D, p (x + d)

lemma Q_le (h : US K p) (D : Submodule K E) (x : E) {d : E} (hd : d ∈ D) : Q p D x ≤ p (x + d) :=
  ciInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact h.nonneg _⟩ (⟨d, hd⟩ : D)

lemma Q_le_self (h : US K p) (D : Submodule K E) (x : E) : Q p D x ≤ p x := by simpa using Q_le h D x D.zero_mem

lemma Q_lt (h : US K p) (D : Submodule K E) (x : E) {r : ℝ} : Q p D x < r ↔ ∃ d ∈ D, p (x + d) < r := by
  constructor
  · intro hr
    obtain ⟨d, hd⟩ := exists_lt_of_ciInf_lt hr
    exact ⟨d, d.2, hd⟩
  · rintro ⟨d, hd, hr⟩
    exact (Q_le h D x hd).trans_lt hr

lemma le_of_lt_imp {a b : ℝ} (h : ∀ r, b < r → a < r) : a ≤ b := le_of_forall_gt h

lemma eq_of_lt_iff {a b : ℝ} (h : ∀ r, a < r ↔ b < r) : a = b :=
  le_antisymm (le_of_lt_imp fun r hr => (h r).mpr hr) (le_of_lt_imp fun r hr => (h r).mp hr)

lemma Q_nonneg (h : US K p) (D : Submodule K E) (x : E) : 0 ≤ Q p D x := Real.iInf_nonneg fun _ => h.nonneg _

lemma Q_US (h : US K p) (D : Submodule K E) : US K (Q p D) where
  nonneg := Q_nonneg h D
  smul c x := by
    by_cases hc : c = 0
    · subst hc
      refine le_antisymm ?_ (by simpa using Q_nonneg h D _)
      have := Q_le_self h D ((0 : K) • x)
      simpa [h.zero] using this
    have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine eq_of_lt_iff fun r => ?_
    rw [Q_lt h, ← lt_div_iff₀' hc', Q_lt h]
    constructor
    · rintro ⟨d, hd, hr⟩
      refine ⟨c⁻¹ • d, D.smul_mem _ hd, ?_⟩
      rw [lt_div_iff₀' hc', ← h.smul, smul_add, smul_inv_smul₀ hc]
      exact hr
    · rintro ⟨d, hd, hr⟩
      refine ⟨c • d, D.smul_mem _ hd, ?_⟩
      rwa [← smul_add, h.smul, ← lt_div_iff₀' hc']
  add x y := by
    refine le_of_lt_imp fun r hr => ?_
    obtain ⟨d, hd, h1⟩ := (Q_lt h D x).mp ((le_max_left _ _).trans_lt hr)
    obtain ⟨e, he, h2⟩ := (Q_lt h D y).mp ((le_max_right _ _).trans_lt hr)
    refine (Q_lt h D _).mpr ⟨d + e, D.add_mem hd he, ?_⟩
    rw [add_add_add_comm]
    exact h.add_lt h1 h2

lemma Q_add (h : US K p) (D : Submodule K E) (x : E) {d : E} (hd : d ∈ D) : Q p D (x + d) = Q p D x := by
  refine eq_of_lt_iff fun r => ?_
  rw [Q_lt h, Q_lt h]
  constructor
  · rintro ⟨e, he, hr⟩
    exact ⟨d + e, D.add_mem hd he, by rwa [← add_assoc]⟩
  · rintro ⟨e, he, hr⟩
    exact ⟨-d + e, D.add_mem (D.neg_mem hd) he, by rwa [add_assoc, add_neg_cancel_left]⟩

lemma Q_mem (h : US K p) (D : Submodule K E) {d : E} (hd : d ∈ D) : Q p D d = 0 := by
  have := Q_add h D 0 hd
  rw [zero_add] at this
  rw [this, (Q_US h D).zero]

lemma Q_sup_lt (h : US K p) (D : Submodule K E) (x y : E) {r : ℝ} :
    Q p (D ⊔ Submodule.span K {x}) y < r ↔ ∃ c : K, Q p D (y + c • x) < r := by
  rw [Q_lt h]
  constructor
  · rintro ⟨d, hd, hr⟩
    obtain ⟨e, he, z, hz, rfl⟩ := Submodule.mem_sup.mp hd
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨c, (Q_lt h D _).mpr ⟨e, he, by rwa [add_assoc, add_comm (c • x)]⟩⟩
  · rintro ⟨c, hr⟩
    obtain ⟨e, he, hr⟩ := (Q_lt h D _).mp hr
    exact ⟨e + c • x, Submodule.add_mem_sup he (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)), by
      rwa [add_comm e, ← add_assoc]⟩

/-- The number is a value of the field. -/
def Val (K : Type) [DenselyNormedField K] (t : ℝ) : Prop := ∃ c : K, c ≠ 0 ∧ t = ‖c‖

lemma Val.mul {t : ℝ} (h : Val K t) {c : K} (hc : c ≠ 0) : Val K (‖c‖ * t) := by
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨c * b, mul_ne_zero hc hb, by rw [norm_mul]⟩

lemma Val_mul_iff {t : ℝ} {c : K} (hc : c ≠ 0) : Val K (‖c‖ * t) ↔ Val K t := by
  refine ⟨fun h => ?_, fun h => h.mul hc⟩
  have := h.mul (inv_ne_zero hc)
  rwa [← mul_assoc, ← norm_mul, inv_mul_cancel₀ hc, norm_one, one_mul] at this

/-- The subspace of dimension two: the classes of the two distances do not depend on the order, up to order. -/
lemma swap_aux (h : US K p) (D : Submodule K E) (x y : E) (hlt : Q p (D ⊔ Submodule.span K {x}) y < Q p D y) :
    ∃ c : K, c ≠ 0 ∧ Q p D y = ‖c‖ * Q p D x ∧
      Q p (D ⊔ Submodule.span K {y}) x ≤ ‖c⁻¹‖ * Q p (D ⊔ Submodule.span K {x}) y := by
  have hq := Q_US h D
  have key : ∀ c : K, Q p D (y + c • x) < Q p D y → c ≠ 0 ∧ Q p D y = ‖c‖ * Q p D x := by
    intro c hc
    have h1 : Q p D y ≤ ‖c‖ * Q p D x := by
      by_contra! hn
      have : Q p D ((y + c • x) - c • x) < Q p D y := (hq.sub _ _).trans_lt (max_lt hc (by rwa [hq.smul]))
      rw [add_sub_cancel_right] at this
      exact lt_irrefl _ this
    have h2 : ‖c‖ * Q p D x ≤ Q p D y := by
      rw [← hq.smul, show c • x = (y + c • x) - y by abel]
      exact (hq.sub _ _).trans (max_le hc.le le_rfl)
    refine ⟨?_, le_antisymm h1 h2⟩
    rintro rfl
    simp at hc
  obtain ⟨c, hc⟩ := (Q_sup_lt h D x y).mp hlt
  obtain ⟨hc0, hcy⟩ := key c hc
  have hx : 0 < Q p D x := by
    have : 0 < Q p D y := (Q_nonneg h _ _).trans_lt hlt
    rw [hcy] at this
    exact pos_of_mul_pos_right this (norm_nonneg _)
  refine ⟨c, hc0, hcy, ?_⟩
  rw [norm_inv, ← div_eq_inv_mul, le_div_iff₀' (norm_pos_iff.mpr hc0)]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  by_cases hry : r ≤ Q p D y
  · obtain ⟨c', hc'⟩ := (Q_sup_lt h D x y).mp hr
    obtain ⟨hc0', hcy'⟩ := key c' (hc'.trans_le hry)
    have hcc : ‖c'‖ = ‖c‖ := mul_right_cancel₀ hx.ne' (hcy'.symm.trans hcy)
    have h3 : Q p (D ⊔ Submodule.span K {y}) x < r / ‖c‖ := by
      refine (Q_sup_lt h D y x).mpr ⟨c'⁻¹, ?_⟩
      have : x + c'⁻¹ • y = c'⁻¹ • (y + c' • x) := by rw [smul_add, inv_smul_smul₀ hc0', add_comm]
      rw [this, hq.smul, norm_inv, hcc, ← div_eq_inv_mul]
      gcongr
    rw [lt_div_iff₀' (norm_pos_iff.mpr hc0)] at h3
    exact h3.le
  · push Not at hry
    have h3 : Q p (D ⊔ Submodule.span K {y}) x ≤ Q p D x := by
      refine le_of_lt_imp fun s hs => (Q_sup_lt h D y x).mpr ⟨0, by simpa using hs⟩
    calc _ ≤ ‖c‖ * Q p D x := by gcongr
      _ = Q p D y := hcy.symm
      _ ≤ r := hry.le

open Classical in
/-- One or zero. -/
noncomputable def ind (P : Prop) : ℕ := if P then 1 else 0

lemma ind_congr {P P' : Prop} (h : P ↔ P') : ind P = ind P' := by rw [propext h]

lemma swap (h : US K p) (D : Submodule K E) (x y : E) :
    ind (Val K (Q p D x)) + ind (Val K (Q p (D ⊔ Submodule.span K {x}) y)) =
      ind (Val K (Q p D y)) + ind (Val K (Q p (D ⊔ Submodule.span K {y}) x)) := by
  have hle : ∀ x y, Q p (D ⊔ Submodule.span K {x}) y ≤ Q p D y := fun x y =>
    le_of_lt_imp fun s hs => (Q_sup_lt h D x y).mpr ⟨0, by simpa using hs⟩
  have main1 : ∀ x y, Q p (D ⊔ Submodule.span K {x}) y < Q p D y →
      ind (Val K (Q p D x)) + ind (Val K (Q p (D ⊔ Submodule.span K {x}) y)) =
      ind (Val K (Q p D y)) + ind (Val K (Q p (D ⊔ Submodule.span K {y}) x)) := by
    intro x y hlt
    obtain ⟨c, hc, h1, h2⟩ := swap_aux h D x y hlt
    have hcp := norm_pos_iff.mpr hc
    have hlt' : Q p (D ⊔ Submodule.span K {y}) x < Q p D x := by
      refine h2.trans_lt ?_
      rw [norm_inv, inv_mul_lt_iff₀ hcp, ← h1]
      exact hlt
    obtain ⟨c', hc', h1', h2'⟩ := swap_aux h D y x hlt'
    have hx : 0 < Q p D x := (Q_nonneg h _ _).trans_lt hlt'
    have hcc : ‖c'‖ * ‖c‖ = 1 := by
      rw [h1, ← mul_assoc] at h1'
      exact (mul_eq_right₀ hx.ne').mp h1'.symm
    have hcc' : ‖c'⁻¹‖ = ‖c‖ := by rw [norm_inv]; exact inv_eq_of_mul_eq_one_right hcc
    rw [hcc'] at h2'
    have h3 : Q p (D ⊔ Submodule.span K {x}) y = ‖c‖ * Q p (D ⊔ Submodule.span K {y}) x := by
      refine le_antisymm h2' ?_
      rwa [norm_inv, ← div_eq_inv_mul, le_div_iff₀' hcp] at h2
    rw [h3, h1, ind_congr (Val_mul_iff hc), ind_congr (Val_mul_iff hc)]
  rcases (hle x y).lt_or_eq with hlt | h1
  · exact main1 x y hlt
  · rcases (hle y x).lt_or_eq with hlt | h2
    · exact (main1 y x hlt).symm
    · rw [h1, h2, add_comm]

end semi


section chains
variable {K : Type} [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E]

/-- A chain of subspaces, each of codimension one in the next, with the number of the steps whose distance is a value. -/
inductive Ch (p : E → ℝ) (D' : Submodule K E) : Submodule K E → ℕ → Prop
  | refl : Ch p D' D' 0
  | step {D : Submodule K E} {m : ℕ} (x : E) (hx : x ∉ D) (h : Ch p D' (D ⊔ Submodule.span K {x}) m) :
      Ch p D' D (m + ind (Val K (Q p D x)))

variable {p : E → ℝ} {D' : Submodule K E}

lemma Ch.le {D : Submodule K E} {m : ℕ} (h : Ch p D' D m) : D ≤ D' := by
  induction h with
  | refl => exact le_rfl
  | step x _ _ ih => exact le_sup_left.trans ih

lemma Ch.inv {D : Submodule K E} {m : ℕ} (h : Ch p D' D m) : (D = D' ∧ m = 0) ∨
    ∃ x, x ∉ D ∧ ∃ k, Ch p D' (D ⊔ Submodule.span K {x}) k ∧ m = k + ind (Val K (Q p D x)) := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step x hx h => exact Or.inr ⟨x, hx, _, h, rfl⟩

lemma lt_sup {D : Submodule K E} {x : E} (hx : x ∉ D) : D < D ⊔ Submodule.span K {x} :=
  lt_of_le_of_ne le_sup_left fun h => hx (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))

lemma Ch.trans' {D : Submodule K E} {D'' : Submodule K E} {m k : ℕ} (h : Ch p D' D m) (h' : Ch p D'' D' k) :
    Ch p D'' D (m + k) := by
  induction h with
  | refl => simpa using h'
  | step x hx _ ih => exact Nat.add_right_comm _ _ _ ▸ Ch.step x hx ih

/-- Chains in which every distance that is a value is attained. -/
inductive Cha (p : E → ℝ) (D' : Submodule K E) : Submodule K E → ℕ → Prop
  | refl : Cha p D' D' 0
  | step {D : Submodule K E} {m : ℕ} (x : E) (hx : x ∉ D)
      (ha : ∀ c : K, c ≠ 0 → Q p D x = ‖c‖ → ∃ d ∈ D, p (x + d) ≤ ‖c‖) (h : Cha p D' (D ⊔ Submodule.span K {x}) m) :
      Cha p D' D (m + ind (Val K (Q p D x)))

lemma Cha.trans' {D : Submodule K E} {D'' : Submodule K E} {m k : ℕ} (h : Cha p D' D m) (h' : Cha p D'' D' k) :
    Cha p D'' D (m + k) := by
  induction h with
  | refl => simpa using h'
  | step x hx ha _ ih => exact Nat.add_right_comm _ _ _ ▸ Cha.step x hx ha ih

lemma Cha.ch {D : Submodule K E} {m : ℕ} (h : Cha p D' D m) : Ch p D' D m := by
  induction h with
  | refl => exact Ch.refl
  | step x hx _ _ ih => exact Ch.step x hx ih

variable [FiniteDimensional K E]

lemma Ch.exists (p : E → ℝ) (D' : Submodule K E) : ∀ n, ∀ D : Submodule K E, D ≤ D' → Module.finrank K D' ≤ Module.finrank K D + n →
    ∃ m, Ch p D' D m := by
  intro n
  induction n with
  | zero =>
    intro D h hf
    have := Submodule.eq_of_le_of_finrank_le h (by simpa using hf)
    exact this ▸ ⟨0, Ch.refl⟩
  | succ n ih =>
    intro D h hf
    by_cases hD : D' ≤ D
    · exact le_antisymm h hD ▸ ⟨0, Ch.refl⟩
    · obtain ⟨x, hx', hx⟩ := Set.not_subset.mp hD
      have h1 : D ⊔ Submodule.span K {x} ≤ D' := sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr hx')
      have h2 := Submodule.finrank_lt_finrank_of_lt (lt_sup hx)
      obtain ⟨m, hm⟩ := ih _ h1 (by omega)
      exact ⟨_, Ch.step x hx hm⟩

/-- The number of the steps whose distance is a value depends only on the two ends. -/
lemma Ch.unique (h : US K p) : ∀ n, ∀ D : Submodule K E, Module.finrank K D' ≤ Module.finrank K D + n → ∀ m m',
    Ch p D' D m → Ch p D' D m' → m = m' := by
  intro n
  induction n with
  | zero =>
    intro D hf m m' h1 h2
    have := Submodule.eq_of_le_of_finrank_le h1.le (by simpa using hf)
    have key : ∀ m, Ch p D' D m → m = 0 := fun m hm => by
      rcases hm.inv with ⟨-, h0⟩ | ⟨x, hx, k, hk, -⟩
      · exact h0
      · exact ((lt_sup hx).not_ge (this ▸ hk.le)).elim
    rw [key m h1, key m' h2]
  | succ n ih =>
    intro D hf m m' h1 h2
    rcases h1.inv with ⟨e, h0⟩ | ⟨x, hx, k, hk, rfl⟩ <;> rcases h2.inv with ⟨e', h0'⟩ | ⟨y, hy, k', hk', rfl⟩
    · rw [h0, h0']
    · exact ((lt_sup hy).not_ge (e ▸ hk'.le)).elim
    · exact ((lt_sup hx).not_ge (e' ▸ hk.le)).elim
    have fx := Submodule.finrank_lt_finrank_of_lt (lt_sup hx)
    have fy := Submodule.finrank_lt_finrank_of_lt (lt_sup hy)
    by_cases hyx : y ∈ D ⊔ Submodule.span K {x}
    · obtain ⟨d, hd, z, hz, rfl⟩ := Submodule.mem_sup.mp hyx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hc : c ≠ 0 := by rintro rfl; simp at hy; exact hy hd
      have e1 : D ⊔ Submodule.span K {d + c • x} = D ⊔ Submodule.span K {x} := by
        refine le_antisymm (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hyx))
          (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_))
        have h3 : c⁻¹ • ((d + c • x) - d) ∈ D ⊔ Submodule.span K {d + c • x} := Submodule.smul_mem _ _
          (Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) (Submodule.mem_sup_left hd))
        rwa [add_sub_cancel_left, inv_smul_smul₀ hc] at h3
      rw [e1] at hk'
      rw [ih _ (by omega) k k' hk hk', add_comm d, Q_add h D _ hd, (Q_US h D).smul, ind_congr (Val_mul_iff hc)]
    · have hx' : x ∉ D ⊔ Submodule.span K {y} := by
        intro hxy
        obtain ⟨d, hd, z, hz, rfl⟩ := Submodule.mem_sup.mp hxy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have hc : c ≠ 0 := by rintro rfl; simp at hx; exact hx hd
        refine hyx ?_
        have h3 : c⁻¹ • ((d + c • y) - d) ∈ D ⊔ Submodule.span K {d + c • y} := Submodule.smul_mem _ _
          (Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) (Submodule.mem_sup_left hd))
        rwa [add_sub_cancel_left, inv_smul_smul₀ hc] at h3
      have e1 : D ⊔ Submodule.span K {y} ⊔ Submodule.span K {x} = D ⊔ Submodule.span K {x} ⊔ Submodule.span K {y} := sup_right_comm _ _ _
      have hle : D ⊔ Submodule.span K {x} ⊔ Submodule.span K {y} ≤ D' := sup_le hk.le (le_sup_right.trans hk'.le)
      obtain ⟨k₀, hk₀⟩ := Ch.exists p D' (Module.finrank K D') _ hle (by omega)
      have r1 := ih _ (by omega) _ _ hk (Ch.step y hyx hk₀)
      have r2 := ih _ (by omega) _ _ hk' (Ch.step x hx' (e1 ▸ hk₀))
      have := swap h D x y
      omega
end chains

section families
variable {K : Type} [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E]

/-- Independence modulo the vectors of seminorm less than one. -/
def Ind (K : Type) [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E] (p : E → ℝ) {s : ℕ} (v : Fin s → E) : Prop :=
  ∀ c : Fin s → K, (∀ j, ‖c j‖ ≤ 1) → p (∑ j, c j • v j) < 1 → ∀ j, ‖c j‖ < 1

/-- There are `s` independent vectors of seminorm at most one in the subspace. -/
def Fam (p : E → ℝ) (D : Submodule K E) (s : ℕ) : Prop :=
  ∃ v : Fin s → E, (∀ j, v j ∈ D) ∧ (∀ j, p (v j) ≤ 1) ∧ Ind K p v

variable {p : E → ℝ}

lemma Fam.bot (h : US K p) {s : ℕ} (hs : Fam p (⊥ : Submodule K E) s) : s = 0 := by
  obtain ⟨v, h1, -, h3⟩ := hs
  by_contra h0
  have : ∀ j, v j = 0 := fun j => (Submodule.mem_bot K).mp (h1 j)
  have := h3 (fun _ => 1) (fun _ => by simp) (by simp [this, h.zero]) ⟨0, Nat.pos_of_ne_zero h0⟩
  simp at this

/-- Independent vectors in a subspace that is larger by one dimension. -/
lemma Fam.down [IsUltrametricDist K] (h : US K p) {D : Submodule K E} {x : E} {s : ℕ} (hs : Fam p (D ⊔ Submodule.span K {x}) s) :
    Fam p D s ∨ (∃ s', s = s' + 1 ∧ Fam p D s' ∧ Val K (Q p D x) ∧ ∃ c : K, c ≠ 0 ∧ Q p D (c • x) = 1 ∧ ∃ d ∈ D, p (c • x + d) ≤ 1) := by
  classical
  obtain ⟨v, h1, h2, h3⟩ := hs
  have hq := Q_US h D
  by_cases hall : ∀ j, Q p D (v j) < 1
  · left
    choose d hd hd' using fun j => (Q_lt h D (v j)).mp (hall j)
    refine ⟨fun j => -d j, fun j => D.neg_mem (hd j), fun j => ?_, fun c hc hlt => h3 c hc ?_⟩
    · rw [h.neg, show d j = (v j + d j) - v j by abel]
      exact (h.sub _ _).trans (max_le (hd' j).le (h2 j))
    · have e : ∑ j, c j • v j = ∑ j, c j • (v j + d j) + ∑ j, c j • -d j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← smul_add, add_neg_cancel_right]
      rw [e]
      refine h.add_lt (h.sum_lt _ _ one_pos fun j _ => ?_) hlt
      rw [h.smul]
      exact (mul_le_of_le_one_left (h.nonneg _) (hc j)).trans_lt (hd' j)
  · right
    push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hq1 : Q p D (v j₀) = 1 := le_antisymm ((Q_le_self h D _).trans (h2 j₀)) hj₀
    have hv : ∀ j, ∃ a : K, ∃ d ∈ D, v j = a • x + d := fun j => by
      obtain ⟨d, hd, z, hz, e⟩ := Submodule.mem_sup.mp (h1 j)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact ⟨c, d, hd, by rw [← e, add_comm]⟩
    choose a d hd hvd using hv
    have hqv : ∀ j, Q p D (v j) = ‖a j‖ * Q p D x := fun j => by rw [hvd, Q_add h D _ (hd j), hq.smul]
    have ha0 : a j₀ ≠ 0 := by
      intro h0
      have := hqv j₀
      rw [hq1, h0] at this
      simp at this
    have hx1 : ‖a j₀‖ * Q p D x = 1 := by rw [← hqv, hq1]
    have hxp : 0 < Q p D x := by
      refine lt_of_le_of_ne (Q_nonneg h _ _) fun h0 => ?_
      rw [← h0] at hx1; simp at hx1
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := j₀.pos; omega⟩
    refine ⟨s', rfl, ?_, ⟨(a j₀)⁻¹, inv_ne_zero ha0, by rw [norm_inv]; exact eq_inv_of_mul_eq_one_right hx1⟩,
      a j₀, ha0, by rw [hq.smul, hx1], d j₀, hd j₀, by rw [← hvd]; exact h2 j₀⟩
    let e : Fin s' → K := fun j => a (j₀.succAbove j) * (a j₀)⁻¹
    have he : ∀ j, ‖e j‖ ≤ 1 := fun j => by
      have h4 := (Q_le_self h D _).trans (h2 (j₀.succAbove j))
      rw [hqv, ← hx1] at h4
      have h5 := le_of_mul_le_mul_right h4 hxp
      simp only [e, norm_mul, norm_inv]
      rwa [← div_eq_mul_inv, div_le_one (norm_pos_iff.mpr ha0)]
    refine ⟨fun j => v (j₀.succAbove j) - e j • v j₀, fun j => ?_, fun j => ?_, fun c hc hlt => ?_⟩
    · have : v (j₀.succAbove j) - e j • v j₀ = d (j₀.succAbove j) - e j • d j₀ := by
        rw [hvd, hvd j₀, smul_add, smul_smul]
        simp only [e]
        rw [inv_mul_cancel_right₀ ha0]
        abel
      change v (j₀.succAbove j) - e j • v j₀ ∈ D
      rw [this]
      exact D.sub_mem (hd _) (D.smul_mem _ (hd _))
    · refine (h.sub _ _).trans (max_le (h2 _) ?_)
      rw [h.smul]
      exact mul_le_one₀ (he j) (h.nonneg _) (h2 _)
    · have e1 : ∑ j, c j • (v (j₀.succAbove j) - e j • v j₀) =
          ∑ j, (j₀.insertNth (-∑ i, c i * e i) c : Fin (s' + 1) → K) j • v j := by
        rw [Fin.sum_univ_succAbove _ j₀]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, smul_sub, Finset.sum_sub_distrib, neg_smul,
          Finset.sum_smul, mul_smul]
        abel
      rw [e1] at hlt
      have h4 := h3 _ (fun j => ?_) hlt
      · intro j
        simpa using h4 (j₀.succAbove j)
      · refine Fin.succAboveCases j₀ ?_ (fun i => ?_) j
        · simp only [Fin.insertNth_apply_same, norm_neg]
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
          rw [norm_mul]
          exact mul_le_one₀ (hc i) (norm_nonneg _) (he i)
        · simpa using hc i

end families


section core
variable {K : Type} [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E]

/-- A distance equal to one is attained. -/
def Att (K : Type) [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E] (p : E → ℝ) : Prop :=
  ∀ (D : Submodule K E) (x : E), Q p D x = 1 → ∃ d ∈ D, p (x + d) ≤ 1

variable {p : E → ℝ}

lemma Q_le_of_le (h : US K p) {D D' : Submodule K E} (hD : D ≤ D') (x : E) : Q p D' x ≤ Q p D x :=
  le_of_lt_imp fun r hr => by
    obtain ⟨d, hd, h1⟩ := (Q_lt h D x).mp hr
    exact (Q_lt h D' x).mpr ⟨d, hD hd, h1⟩

lemma Q_bot (p : E → ℝ) (x : E) : Q p (⊥ : Submodule K E) x = p x := by
  have : ∀ d : (⊥ : Submodule K E), p (x + d) = p x := fun d => by rw [(Submodule.mem_bot K).mp d.2, add_zero]
  simp only [Q, this, ciInf_const]

/-- Along a chain, the independent vectors of a larger subspace. -/
lemma Ch.fam_le [IsUltrametricDist K] (h : US K p) {D D' : Submodule K E} {m : ℕ} (hc : Ch p D' D m) :
    ∀ s, Fam p D' s → ∃ s', Fam p D s' ∧ s ≤ s' + m := by
  induction hc with
  | refl => exact fun s hs => ⟨s, hs, le_rfl⟩
  | step x hx _ ih =>
    intro s hs
    obtain ⟨s1, h1, h2⟩ := ih s hs
    rcases h1.down h with h3 | ⟨s', rfl, h3, h4, -⟩
    · exact ⟨s1, h3, by omega⟩
    · refine ⟨s', h3, ?_⟩
      rw [ind, if_pos h4]
      omega

/-- With attained distances, a chain gives independent vectors. -/
lemma Cha.fam [IsUltrametricDist K] (h : US K p) {D D' : Submodule K E} {m : ℕ} (hc : Cha p D' D m) :
    ∃ v : Fin m → E, (∀ j, v j ∈ D') ∧ (∀ j, p (v j) ≤ 1) ∧ Ind K (Q p D) v := by
  induction hc with
  | refl => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun c _ _ j => j.elim0⟩
  | @step D m x hx ha hch ih =>
    obtain ⟨v, h1, h2, h3⟩ := ih
    by_cases hV : Val K (Q p D x)
    · rw [ind, if_pos hV]
      obtain ⟨c, hc, hcx⟩ := hV
      have hq := Q_US h D
      have hq' := Q_US h (D ⊔ Submodule.span K {x})
      have e1 : Q p D (c⁻¹ • x) = 1 := by
        rw [hq.smul, hcx, ← norm_mul, inv_mul_cancel₀ hc, norm_one]
      obtain ⟨d, hd, hd1⟩ : ∃ d ∈ D, p (c⁻¹ • x + d) ≤ 1 := by
        obtain ⟨d, hd, h4⟩ := ha c hc hcx
        refine ⟨c⁻¹ • d, D.smul_mem _ hd, ?_⟩
        rw [← smul_add, h.smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hc), mul_one]
        exact h4
      have hu : c⁻¹ • x + d ∈ D ⊔ Submodule.span K {x} := Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))) (Submodule.mem_sup_left hd)
      refine ⟨Fin.cons (c⁻¹ • x + d) v, fun j => ?_, fun j => ?_, fun a ha' hlt => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) j
        · exact hch.ch.le hu
        · exact h1 i
      · refine Fin.cases ?_ (fun i => ?_) j
        · exact hd1
        · exact h2 i
      · rw [Fin.sum_univ_succ] at hlt
        simp only [Fin.cons_zero, Fin.cons_succ] at hlt
        have h4 := (Q_le_of_le h (le_sup_left : D ≤ D ⊔ Submodule.span K {x}) _).trans_lt hlt
        rw [add_comm, Q_add h _ _ (Submodule.smul_mem _ _ hu)] at h4
        have h5 := h3 (fun i => a i.succ) (fun i => ha' _) h4
        refine fun j => Fin.cases ?_ (fun i => h5 i) j
        have h6 : Q p D (∑ i : Fin m, a i.succ • v i) < 1 := by
          refine hq.sum_lt _ _ one_pos fun i _ => (Q_le_self h D _).trans_lt ?_
          rw [h.smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (h2 i)).trans_lt (h5 i)
        have h7 := (hq.sub _ _).trans_lt (max_lt hlt h6)
        rw [add_sub_cancel_right, hq.smul, Q_add h D _ hd, e1, mul_one] at h7
        exact h7
    · rw [ind, if_neg hV]
      exact ⟨v, h1, h2, fun c hc hlt => h3 c hc ((Q_le_of_le h le_sup_left _).trans_lt hlt)⟩

lemma Ch.fam_le_bot [IsUltrametricDist K] (h : US K p) {D' : Submodule K E} {m s : ℕ} (hc : Ch p D' ⊥ m) (hs : Fam p D' s) : s ≤ m := by
  obtain ⟨s', h1, h2⟩ := hc.fam_le h s hs
  have := h1.bot h
  omega

lemma Att.smul (h : US K p) (ha : Att K p) (D : Submodule K E) (x : E) (c : K) (hc : c ≠ 0) (hx : Q p D x = ‖c‖) :
    ∃ d ∈ D, p (x + d) ≤ ‖c‖ := by
  have hc' := norm_pos_iff.mpr hc
  obtain ⟨d, hd, h1⟩ := ha D (c⁻¹ • x) (by rw [(Q_US h D).smul, hx, norm_inv, inv_mul_cancel₀ hc'.ne'])
  refine ⟨c • d, D.smul_mem _ hd, ?_⟩
  have : x + c • d = c • (c⁻¹ • x + d) := by rw [smul_add, smul_inv_smul₀ hc]
  rw [this, h.smul]
  exact mul_le_of_le_one_right hc'.le h1

lemma Ch.cha (h : US K p) (ha : Att K p) {D D' : Submodule K E} {m : ℕ} (hc : Ch p D' D m) : Cha p D' D m := by
  induction hc with
  | refl => exact Cha.refl
  | step x hx _ ih => exact Cha.step x hx (ha.smul h _ x) ih

lemma Cha.fam_top [IsUltrametricDist K] (h : US K p) {m : ℕ} (hc : Cha p (⊤ : Submodule K E) ⊥ m) : Fam p (⊤ : Submodule K E) m := by
  obtain ⟨v, h1, h2, h3⟩ := hc.fam h
  refine ⟨v, h1, h2, ?_⟩
  have : Q p (⊥ : Submodule K E) = p := funext (Q_bot p)
  rwa [this] at h3

/-- The criterion for a seminorm. -/
lemma core [IsUltrametricDist K] [FiniteDimensional K E] (h : US K p) {m : ℕ} (hc : Ch p (⊤ : Submodule K E) ⊥ m) :
    Att K p ↔ Fam p (⊤ : Submodule K E) m := by
  constructor
  · exact fun ha => (hc.cha h ha).fam_top h
  · intro hF D x hx
    by_contra hn
    push Not at hn
    have hxD : x ∉ D := fun hd => by rw [Q_mem h D hd] at hx; exact zero_ne_one hx
    obtain ⟨k1, hk1⟩ := Ch.exists p D (Module.finrank K E) ⊥ bot_le (by simpa using Submodule.finrank_le D)
    obtain ⟨k2, hk2⟩ := Ch.exists p ⊤ (Module.finrank K E) (D ⊔ Submodule.span K {x}) le_top (by simp)
    have h1 := Ch.unique h (Module.finrank K E) ⊥ (by simp) _ _ hc (hk1.trans' (Ch.step x hxD hk2))
    rw [ind, if_pos ⟨1, one_ne_zero, by rw [hx, norm_one]⟩] at h1
    obtain ⟨s, h2, h3⟩ := hk2.fam_le h m hF
    rcases h2.down h with h4 | ⟨s', -, -, -, c, hc0, hc1, d, hd, hcd⟩
    · have := hk1.fam_le_bot h h4
      omega
    · rw [(Q_US h D).smul, hx, mul_one] at hc1
      refine absurd ?_ (hn (c⁻¹ • d) (D.smul_mem _ hd)).not_ge
      have : x + c⁻¹ • d = c⁻¹ • (c • x + d) := by rw [smul_add, inv_smul_smul₀ hc0]
      rw [this, h.smul, norm_inv, hc1, inv_one, one_mul]
      exact hcd

lemma Q_Q (h : US K p) (D D' : Submodule K E) (x : E) : Q p (D ⊔ D') x = Q (Q p D) D' x := by
  refine eq_of_lt_iff fun r => ?_
  rw [Q_lt h, Q_lt (Q_US h D)]
  constructor
  · rintro ⟨d, hd, hr⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hd
    exact ⟨b, hb, (Q_lt h D _).mpr ⟨a, ha, by rwa [add_assoc, add_comm b]⟩⟩
  · rintro ⟨b, hb, hr⟩
    obtain ⟨a, ha, hr⟩ := (Q_lt h D _).mp hr
    exact ⟨a + b, Submodule.add_mem_sup ha hb, by rwa [add_comm a, ← add_assoc]⟩

lemma sph_line (hK : SphericallyComplete K) [IsUltrametricDist K] (h : US K p) (u x : E) :
    ∃ d ∈ Submodule.span K {u}, p (x + d) ≤ Q p (Submodule.span K {u}) x := by
  rcases (h.nonneg u).eq_or_lt with h0 | hu
  · refine ⟨0, Submodule.zero_mem _, le_of_lt_imp fun r hr => ?_⟩
    obtain ⟨d, hd, h1⟩ := (Q_lt h _ x).mp hr
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hd
    have h2 := h.sub (x + c • u) (c • u)
    rw [add_sub_cancel_right, h.smul, ← h0, mul_zero] at h2
    rw [add_zero]
    exact h2.trans_lt (max_lt h1 ((h.nonneg _).trans_lt h1))
  · set q := Q p (Submodule.span K {u}) x with hqd
    have hq0 : 0 ≤ q := Q_nonneg h _ _
    let ρ : ℕ → ℝ := fun n => q + 1 / ((n : ℝ) + 1)
    have hρ : ∀ n, q < ρ n := fun n => by simp only [ρ]; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                                          linarith
    have hρa : Antitone ρ := fun a b hab => by simp only [ρ]; gcongr
    have hz : ∀ n, ∃ c : K, p (x + c • u) < ρ n := fun n => by
      obtain ⟨d, hd, h1⟩ := (Q_lt h _ x).mp (hρ n)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hd
      exact ⟨c, h1⟩
    choose z hz using hz
    obtain ⟨c, hc⟩ := hK z (fun n => ρ n / p u) (fun n => div_nonneg (hq0.trans (hρ n).le) hu.le)
      (fun a b hab => div_le_div_of_nonneg_right (hρa hab) hu.le) (fun n c hc => by
        rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hu, ← h.smul] at hc ⊢
        have e : (c - z n) • u = (c - z (n + 1)) • u + ((x + z (n + 1) • u) - (x + z n • u)) := by module
        rw [e]
        exact h.add_le (hc.trans (hρa n.le_succ)) ((h.sub _ _).trans (max_le ((hz _).le.trans (hρa n.le_succ)) (hz n).le)))
    refine ⟨c • u, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u), ?_⟩
    have h1 : ∀ n, p (x + c • u) ≤ ρ n := fun n => by
      have h2 := Set.mem_iInter.mp hc n
      rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hu, ← h.smul] at h2
      have e : x + c • u = (x + z n • u) + (c - z n) • u := by module
      rw [e]
      exact h.add_le (hz n).le h2
    have h2 : Filter.Tendsto ρ Filter.atTop (nhds (q + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h2
    exact ge_of_tendsto' h2 h1

lemma sph_all (hK : SphericallyComplete K) [IsUltrametricDist K] [FiniteDimensional K E] (D : Submodule K E) :
    ∀ p : E → ℝ, US K p → ∀ x, ∃ d ∈ D, p (x + d) ≤ Q p D x := by
  refine Submodule.fg_induction (motive := fun D _ => ∀ p : E → ℝ, US K p → ∀ x, ∃ d ∈ D, p (x + d) ≤ Q p D x)
    (fun u p h x => sph_line hK h u x) (fun D D' _ _ h1 h2 p h x => ?_) D (IsNoetherian.noetherian D)
  obtain ⟨b, hb, hb'⟩ := h2 _ (Q_US h D) x
  obtain ⟨a, ha, ha'⟩ := h1 p h (x + b)
  refine ⟨b + a, Submodule.add_mem _ (Submodule.mem_sup_right hb) (Submodule.mem_sup_left ha), ?_⟩
  rw [← add_assoc, Q_Q h]
  exact ha'.trans hb'

lemma sph_att (hK : SphericallyComplete K) [IsUltrametricDist K] [FiniteDimensional K E] (h : US K p) : Att K p := fun D x hx => by
  obtain ⟨d, hd, h1⟩ := sph_all hK D p h x
  exact ⟨d, hd, h1.trans_eq hx⟩

end core


section nonsph
variable {K : Type} [DenselyNormedField K]

lemma nonsph [IsUltrametricDist K] [CompleteSpace K] (hK : ¬ SphericallyComplete K) :
    ∃ A : Set (K × K), IsBallModule K A ∧ Bornology.IsBounded A ∧ Submodule.span K A = ⊤ ∧
      Edged K A ∧ ¬ StrictlyEpicompact K A := by
  unfold SphericallyComplete at hK
  push Not at hK
  obtain ⟨z, r, hr0, hra, hn, hemp⟩ := hK
  have hball : Antitone fun n => Metric.closedBall (z n) (r n) := antitone_nat_of_succ_le hn
  have hzz : ∀ n k, n ≤ k → ‖z k - z n‖ ≤ r n := fun n k hnk => by
    have := hball hnk (Metric.mem_closedBall_self (hr0 k))
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have hout : ∀ x : K, ∃ m, r m < ‖x - z m‖ := fun x => by
    by_contra! h
    have : x ∈ ⋂ n, Metric.closedBall (z n) (r n) := Set.mem_iInter.mpr fun n => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact h n
    rw [hemp] at this
    exact this
  -- the radii have a positive limit
  obtain ⟨R, hR⟩ : ∃ R, Filter.Tendsto r Filter.atTop (nhds R) :=
    ⟨_, tendsto_atTop_ciInf hra ⟨0, by rintro _ ⟨n, rfl⟩; exact hr0 n⟩⟩
  have hRr : ∀ n, R ≤ r n := fun n => hra.le_of_tendsto hR n
  have hRpos : 0 < R := by
    rcases (ge_of_tendsto' hR hr0).eq_or_lt with h0 | h0
    · exfalso
      have hc : CauchySeq z := by
        refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
        obtain ⟨N, hN⟩ := ((hR.eventually_lt_const (h0 ▸ hε)).exists)
        exact ⟨N, fun k hk => by rw [dist_eq_norm]; exact (hzz N k hk).trans_lt hN⟩
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
      obtain ⟨m, hm⟩ := hout x
      refine absurd ?_ hm.not_ge
      refine le_of_tendsto (hx.sub_const (z m)).norm (Filter.eventually_atTop.mpr ⟨m, fun k hk => hzz m k hk⟩)
    · exact h0
  have hadd : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max
  have hsub : ∀ x y : K, ‖x - y‖ ≤ max ‖x‖ ‖y‖ := fun x y => by
    rw [sub_eq_add_neg, ← norm_neg y]; exact hadd _ _
  -- the norms are constant from some point on
  have hconst : ∀ x : K, ∃ m, ∃ v, R < v ∧ ∀ n, m ≤ n → ‖x - z n‖ = v := fun x => by
    obtain ⟨m, hm⟩ := hout x
    refine ⟨m, ‖x - z m‖, (hRr m).trans_lt hm, fun n hmn => ?_⟩
    have h1 := (hzz m n hmn).trans_lt hm
    have e : x - z n = (x - z m) - (z n - z m) := by ring
    refine le_antisymm ?_ ?_
    · rw [e]; exact (hsub _ _).trans (max_le le_rfl h1.le)
    · by_contra! h2
      have e' : x - z m = (x - z n) + (z n - z m) := by ring
      have h3 := (hadd (x - z n) (z n - z m)).trans_lt (max_lt h2 h1)
      rw [← e'] at h3
      exact lt_irrefl _ h3
  have hv : ∀ a b : K, ∃ m, ∃ v, ∀ n, m ≤ n → ‖a - b * z n‖ = v := fun a b => by
    by_cases hb : b = 0
    · exact ⟨0, ‖a‖, fun n _ => by rw [hb]; simp⟩
    · obtain ⟨m, v, -, h⟩ := hconst (a / b)
      refine ⟨m, ‖b‖ * v, fun n hn => ?_⟩
      rw [← h n hn, ← norm_mul, mul_sub, mul_div_cancel₀ _ hb]
  have hb1 : ∀ a b : K, (∃ m, ∀ n, m ≤ n → ‖a - b * z n‖ ≤ R) → ‖b‖ < 1 := by
    rintro a b ⟨m, hm⟩
    by_cases hb : b = 0
    · rw [hb]; simp
    · obtain ⟨m', v, hRv, h⟩ := hconst (a / b)
      have h1 := hm (max m m') (le_max_left _ _)
      have e : a - b * z (max m m') = b * (a / b - z (max m m')) := by rw [mul_sub, mul_div_cancel₀ _ hb]
      rw [e, norm_mul, h _ (le_max_right _ _)] at h1
      have h2 : ‖b‖ * R < R := (mul_lt_mul_of_pos_left hRv (norm_pos_iff.mpr hb)).trans_le h1
      by_contra! h3
      nlinarith
  let A : Set (K × K) := {x | ∃ m, ∀ n, m ≤ n → ‖x.1 - x.2 * z n‖ ≤ R}
  have hsm : ∀ (c : K) (x : K × K) n, ‖(c • x).1 - (c • x).2 * z n‖ = ‖c‖ * ‖x.1 - x.2 * z n‖ := fun c x n => by
    rw [← norm_mul]; congr 1; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hball' : IsBallModule K A := by
    refine ⟨⟨0, fun n _ => by simpa using hRpos.le⟩, ?_, ?_⟩
    · rintro x ⟨m, hm⟩ y ⟨m', hm'⟩
      refine ⟨max m m', fun n hn => ?_⟩
      have e : (x + y).1 - (x + y).2 * z n = (x.1 - x.2 * z n) + (y.1 - y.2 * z n) := by
        simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [e]
      exact (hadd _ _).trans (max_le (hm n ((le_max_left _ _).trans hn)) (hm' n ((le_max_right _ _).trans hn)))
    · rintro c hc x ⟨m, hm⟩
      exact ⟨m, fun n hn => by rw [hsm]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hm n hn)⟩
  have hsmall : ∀ v : ℝ, ∃ c : K, c ≠ 0 ∧ ‖c‖ * v ≤ R := fun v => by
    obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt K (show 0 < R / (|v| + 1) by positivity)
    refine ⟨c, norm_pos_iff.mp hc0, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hc
    have := le_abs_self v
    nlinarith
  refine ⟨A, hball', ?_, ?_, ?_, ?_⟩
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max R (max ‖z 0‖ (r 0)) + 1, fun x hx => ?_⟩
    have h1 := hb1 x.1 x.2 hx
    obtain ⟨m, hm⟩ := hx
    have h2 := hm m le_rfl
    have h3 : ‖z m‖ ≤ max ‖z 0‖ (r 0) := by
      have e : z m = z 0 + (z m - z 0) := by ring
      rw [e]; exact (hadd _ _).trans (max_le_max le_rfl (hzz 0 m m.zero_le))
    have h4 : ‖x.1‖ ≤ max R (max ‖z 0‖ (r 0)) := by
      have e : x.1 = (x.1 - x.2 * z m) + x.2 * z m := by ring
      rw [e]
      refine (hadd _ _).trans (max_le_max h2 ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1.le).trans h3
    have h5 : 0 ≤ max R (max ‖z 0‖ (r 0)) := hRpos.le.trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by linarith) (by linarith)
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨m, v, h⟩ := hv x.1 x.2
    obtain ⟨c, hc, h1⟩ := hsmall v
    have h2 : c • x ∈ A := ⟨m, fun n hn => by rw [hsm, h n hn]; exact h1⟩
    have h3 := Submodule.smul_mem _ c⁻¹ (Submodule.subset_span (R := K) h2)
    rwa [inv_smul_smul₀ hc] at h3
  · refine Set.Subset.antisymm (fun x hx => Set.mem_iInter₂.mpr fun l hl => ?_) fun x hx => ?_
    · have hl0 : l ≠ 0 := norm_pos_iff.mp (one_pos.trans hl)
      exact (Set.mem_smul_set_iff_inv_smul_mem₀ hl0 _ _).mpr
        (hball'.2.2 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hl.le) x hx)
    · obtain ⟨m, v, h⟩ := hv x.1 x.2
      have h1 : ∀ l : K, 1 < ‖l‖ → v ≤ ‖l‖ * R := fun l hl => by
        obtain ⟨y, ⟨m', hm'⟩, rfl⟩ := Set.mem_iInter₂.mp hx l hl
        rw [← h (max m m') (le_max_left _ _)]
        change ‖(l • y).1 - (l • y).2 * _‖ ≤ _
        rw [hsm]
        exact mul_le_mul_of_nonneg_left (hm' _ (le_max_right _ _)) (norm_nonneg _)
      refine ⟨m, fun n hn => ?_⟩
      rw [h n hn]
      by_contra! h2
      obtain ⟨l, hl1, hl2⟩ := DenselyNormedField.lt_norm_lt (α := K) 1 (v / R) zero_le_one ((one_lt_div hRpos).mpr h2)
      rw [lt_div_iff₀ hRpos] at hl2
      exact absurd (h1 l hl1) hl2.not_ge
  · intro hS
    have h1 := hS K (LinearMap.snd K K K)
    have h2 : (1 : K) ∈ (LinearMap.snd K K K) '' A := by
      rw [h1]
      refine Set.mem_iInter₂.mpr fun l hl => ?_
      have hl0 : 0 < ‖l‖ := one_pos.trans hl
      obtain ⟨n, hn⟩ := (hR.eventually_lt_const (show R < ‖l‖ * R by nlinarith)).exists
      refine ⟨l⁻¹, ⟨(l⁻¹ * z n, l⁻¹), ⟨n, fun k hk => ?_⟩, rfl⟩, ?_⟩
      · change ‖l⁻¹ * z n - l⁻¹ * z k‖ ≤ R
        rw [← mul_sub, norm_mul, norm_inv, inv_mul_le_iff₀ hl0, norm_sub_rev]
        exact (hzz n k hk).trans hn.le
      · change l * l⁻¹ = 1
        exact mul_inv_cancel₀ (norm_pos_iff.mp hl0)
    obtain ⟨x, hx, hx1⟩ := h2
    have h3 := hb1 x.1 x.2 hx
    change x.2 = 1 at hx1
    rw [hx1, norm_one] at h3
    exact lt_irrefl _ h3
end nonsph


section gauge
variable {K : Type} [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E]

/-- The seminorm of `A` on its span. -/
noncomputable def ga (K : Type) [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E] (A : Set E)
    (x : Submodule.span K A) : ℝ := sInf {t | ∃ c : K, ‖c‖ = t ∧ ∃ a ∈ A, (x : E) = c • a}

variable {A : Set E}

lemma ball_smul (hA : IsBallModule K A) {c d : K} (h : ‖c‖ ≤ ‖d‖) {a : E} (ha : a ∈ A) : ∃ b ∈ A, c • a = d • b := by
  by_cases hd : d = 0
  · have : c = 0 := by rw [hd, norm_zero] at h; exact norm_le_zero_iff.mp h
    exact ⟨a, ha, by rw [hd, this]⟩
  · refine ⟨(d⁻¹ * c) • a, hA.2.2 _ ?_ a ha, by rw [smul_smul, mul_inv_cancel_left₀ hd]⟩
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hd), mul_one]
    exact h

lemma ball_add (hA : IsBallModule K A) {c d : K} {a b : E} (ha : a ∈ A) (hb : b ∈ A) :
    ∃ e : K, ‖e‖ = max ‖c‖ ‖d‖ ∧ ∃ f ∈ A, c • a + d • b = e • f := by
  rcases le_total ‖c‖ ‖d‖ with h | h
  · obtain ⟨f, hf, e⟩ := ball_smul hA h ha
    exact ⟨d, (max_eq_right h).symm, f + b, hA.2.1 _ hf _ hb, by rw [e, smul_add]⟩
  · obtain ⟨f, hf, e⟩ := ball_smul hA h hb
    exact ⟨c, (max_eq_left h).symm, a + f, hA.2.1 _ ha _ hf, by rw [e, smul_add]⟩

lemma span_ball (hA : IsBallModule K A) {x : E} (hx : x ∈ Submodule.span K A) : ∃ c : K, ∃ a ∈ A, x = c • a := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, x, hx, (one_smul _ _).symm⟩
  | zero => exact ⟨0, 0, hA.1, (smul_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, a, ha, rfl⟩ := hx
    obtain ⟨d, b, hb, rfl⟩ := hy
    obtain ⟨e, -, f, hf, h⟩ := ball_add (c := c) (d := d) hA ha hb
    exact ⟨e, f, hf, h⟩
  | smul l x _ hx =>
    obtain ⟨c, a, ha, rfl⟩ := hx
    exact ⟨l * c, a, ha, (mul_smul _ _ _).symm⟩

lemma inf_lt {S : Set ℝ} (h0 : ∀ t ∈ S, 0 ≤ t) (hne : S.Nonempty) {r : ℝ} : sInf S < r ↔ ∃ t ∈ S, t < r :=
  csInf_lt_iff ⟨0, h0⟩ hne

lemma ga_lt (hA : IsBallModule K A) (x : Submodule.span K A) {r : ℝ} :
    ga K A x < r ↔ ∃ c : K, ‖c‖ < r ∧ ∃ a ∈ A, (x : E) = c • a := by
  obtain ⟨c, a, ha, h⟩ := span_ball hA x.2
  rw [ga, inf_lt (by rintro _ ⟨c, rfl, -⟩; exact norm_nonneg _) (by exact ⟨_, c, rfl, a, ha, h⟩)]
  constructor
  · rintro ⟨_, ⟨c, rfl, h⟩, hr⟩; exact ⟨c, hr, h⟩
  · rintro ⟨c, hr, h⟩; exact ⟨_, ⟨c, rfl, h⟩, hr⟩

lemma ga_nonneg (x : Submodule.span K A) : 0 ≤ ga K A x :=
  Real.sInf_nonneg (by rintro _ ⟨c, rfl, -⟩; exact norm_nonneg _)

lemma ga_US (hA : IsBallModule K A) : US K (ga K A) where
  nonneg := ga_nonneg
  smul c x := by
    by_cases hc : c = 0
    · subst hc
      refine le_antisymm (le_of_lt_imp fun r hr => (ga_lt hA _).mpr ⟨0, by simpa using hr, 0, hA.1, by simp⟩) ?_
      simpa using ga_nonneg _
    have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine eq_of_lt_iff fun r => ?_
    rw [ga_lt hA, ← lt_div_iff₀' hc', ga_lt hA]
    constructor
    · rintro ⟨d, hd, a, ha, h⟩
      refine ⟨c⁻¹ * d, ?_, a, ha, ?_⟩
      · rw [lt_div_iff₀' hc', ← norm_mul, mul_inv_cancel_left₀ hc]; exact hd
      · rw [mul_smul, ← h, Submodule.coe_smul, inv_smul_smul₀ hc]
    · rintro ⟨d, hd, a, ha, h⟩
      refine ⟨c * d, ?_, a, ha, ?_⟩
      · rwa [norm_mul, ← lt_div_iff₀' hc']
      · rw [Submodule.coe_smul, h, mul_smul]
  add x y := by
    refine le_of_lt_imp fun r hr => ?_
    obtain ⟨c, hc, a, ha, h1⟩ := (ga_lt hA x).mp ((le_max_left _ _).trans_lt hr)
    obtain ⟨d, hd, b, hb, h2⟩ := (ga_lt hA y).mp ((le_max_right _ _).trans_lt hr)
    obtain ⟨e, he, f, hf, h3⟩ := ball_add (c := c) (d := d) hA ha hb
    exact (ga_lt hA _).mpr ⟨e, by rw [he]; exact max_lt hc hd, f, hf, by rw [Submodule.coe_add, h1, h2, h3]⟩

lemma ga_le_one (hA : IsBallModule K A) {x : Submodule.span K A} (hx : (x : E) ∈ A) : ga K A x ≤ 1 :=
  le_of_lt_imp fun r hr => (ga_lt hA x).mpr ⟨1, by simpa using hr, x, hx, (one_smul _ _).symm⟩

lemma mem_of_ga (hA : IsBallModule K A) {x : Submodule.span K A} (hx : ga K A x < 1) : (x : E) ∈ A := by
  obtain ⟨c, hc, a, ha, h⟩ := (ga_lt hA x).mp hx
  rw [h]; exact hA.2.2 c hc.le a ha

lemma dist_eq (hA : IsBallModule K A) (D : Submodule K (Submodule.span K A)) (x : Submodule.span K A) :
    gaugeDist A (D.map (Submodule.span K A).subtype) (x : E) = Q (ga K A) D x := by
  refine eq_of_lt_iff fun r => ?_
  obtain ⟨c, a, ha, h⟩ := span_ball hA x.2
  rw [gaugeDist, inf_lt (by rintro _ ⟨c, rfl, -⟩; exact norm_nonneg _)
    (by exact ⟨_, c, rfl, a, ha, 0, Submodule.zero_mem _, by rw [add_zero, h]⟩), Q_lt (ga_US hA)]
  constructor
  · rintro ⟨_, ⟨c, rfl, a, ha, _, ⟨d, hd, rfl⟩, h⟩, hr⟩
    refine ⟨-d, D.neg_mem hd, (ga_lt hA _).mpr ⟨c, hr, a, ha, ?_⟩⟩
    rw [Submodule.coe_add, h]
    simp
  · rintro ⟨d, hd, hr⟩
    obtain ⟨c, hc, a, ha, h⟩ := (ga_lt hA _).mp hr
    refine ⟨_, ⟨c, rfl, a, ha, _, ⟨-d, D.neg_mem hd, rfl⟩, ?_⟩, hc⟩
    rw [← h]
    simp

/-- Edged sets in terms of the seminorm. -/
lemma edged_iff (hA : IsBallModule K A) : Edged K A ↔ ∀ x : Submodule.span K A, ga K A x ≤ 1 → (x : E) ∈ A := by
  constructor
  · intro h x hx
    refine (Set.ext_iff.mp h (x : E)).mpr ?_
    refine Set.mem_iInter₂.mpr fun l hl => ?_
    obtain ⟨c, hc, a, ha, e⟩ := (ga_lt hA x).mp (hx.trans_lt hl)
    obtain ⟨b, hb, e'⟩ := ball_smul hA hc.le ha
    exact ⟨b, hb, (e.trans e').symm⟩
  · intro h
    refine Set.Subset.antisymm (fun x hx => Set.mem_iInter₂.mpr fun l hl => ?_) fun x hx => ?_
    · obtain ⟨b, hb, e⟩ := ball_smul (c := 1) (d := l) hA (by simpa using hl.le) hx
      exact ⟨b, hb, by rw [← one_smul K x]; exact e.symm⟩
    · have hx' := Set.mem_iInter₂.mp hx
      obtain ⟨l, hl⟩ := NormedField.exists_one_lt_norm K
      obtain ⟨a, ha, e⟩ := hx' l hl
      have hxs : x ∈ Submodule.span K A := e ▸ Submodule.smul_mem _ _ (Submodule.subset_span ha)
      refine h ⟨x, hxs⟩ (le_of_lt_imp fun r hr => ?_)
      obtain ⟨l, h1, h2⟩ := DenselyNormedField.lt_norm_lt (α := K) 1 r zero_le_one hr
      obtain ⟨a, ha, e⟩ := hx' l h1
      exact (ga_lt hA _).mpr ⟨l, h2, a, ha, e.symm⟩

lemma image_ball (hA : IsBallModule K A) {F : Type} [AddCommGroup F] [Module K F] (T : E →ₗ[K] F) : IsBallModule K (T '' A) := by
  refine ⟨⟨0, hA.1, map_zero T⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x + y, hA.2.1 x hx y hy, map_add _ _ _⟩
  · rintro c hc _ ⟨x, hx, rfl⟩
    exact ⟨c • x, hA.2.2 c hc x hx, map_smul _ _ _⟩

/-- Strictly epicompact sets in terms of the seminorm. -/
lemma se_iff [FiniteDimensional K E] (hA : IsBallModule K A) : StrictlyEpicompact K A ↔ Edged K A ∧ Att K (ga K A) := by
  constructor
  · intro h
    have hE : Edged K A := by
      have := h E LinearMap.id
      rwa [show (LinearMap.id : E →ₗ[K] E) '' A = A by simp] at this
    refine ⟨hE, fun D x hx => ?_⟩
    let D' := D.map (Submodule.span K A).subtype
    have h1 : D'.mkQ x ∈ D'.mkQ '' A := by
      rw [h _ D'.mkQ]
      refine Set.mem_iInter₂.mpr fun l hl => ?_
      obtain ⟨d, hd, h2⟩ := (Q_lt (ga_US hA) D x).mp (hx.trans_lt hl)
      obtain ⟨c, hc, a, ha, e⟩ := (ga_lt hA _).mp h2
      obtain ⟨b, hb, e'⟩ := ball_smul hA hc.le ha
      refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
      change l • D'.mkQ b = _
      rw [← map_smul, ← e', ← e, Submodule.coe_add, map_add]
      have : D'.mkQ (d : E) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨d, hd, rfl⟩
      rw [this, add_zero]
    obtain ⟨a, ha, e⟩ := h1
    obtain ⟨d, hd, e'⟩ := (Submodule.Quotient.eq D').mp e
    refine ⟨d, hd, ga_le_one hA ?_⟩
    have : ((x + d : Submodule.span K A) : E) = a := by
      rw [Submodule.coe_add]
      change (x : E) + (Submodule.span K A).subtype d = a
      rw [e']; abel
    rwa [this]
  · rintro ⟨hE, hP⟩ F _ _ _ T
    have hE' := (edged_iff hA).mp hE
    refine (edged_iff (image_ball hA T)).mpr ?_
    rintro ⟨y, hy⟩ hy1
    have hyl : ∀ r : ℝ, 1 < r → ∃ c : K, ‖c‖ < r ∧ ∃ a ∈ A, y = T (c • a) := fun r hr => by
      obtain ⟨c, hc, _, ⟨a, ha, rfl⟩, e⟩ := (ga_lt (image_ball hA T) _).mp (hy1.trans_lt hr)
      exact ⟨c, hc, a, ha, by rw [map_smul]; exact e⟩
    obtain ⟨c, -, a, ha, e⟩ := hyl 2 one_lt_two
    let x : Submodule.span K A := ⟨c • a, Submodule.smul_mem _ _ (Submodule.subset_span ha)⟩
    let D : Submodule K (Submodule.span K A) := (LinearMap.ker T).comap (Submodule.span K A).subtype
    have hQ : Q (ga K A) D x ≤ 1 := le_of_lt_imp fun r hr => by
      obtain ⟨c', hc', a', ha', e'⟩ := hyl r hr
      let x' : Submodule.span K A := ⟨c' • a', Submodule.smul_mem _ _ (Submodule.subset_span ha')⟩
      refine (Q_lt (ga_US hA) D x).mpr ⟨x' - x, ?_, (ga_lt hA _).mpr ⟨c', hc', a', ha', by rw [add_sub_cancel]⟩⟩
      change T ((x' - x : Submodule.span K A) : E) = 0
      rw [Submodule.coe_sub, map_sub]
      change T (c' • a') - T (c • a) = 0
      rw [← e, ← e', sub_self]
    obtain ⟨d, hd, h1⟩ : ∃ d ∈ D, ga K A (x + d) ≤ 1 := by
      rcases hQ.lt_or_eq with h | h
      · obtain ⟨d, hd, h⟩ := (Q_lt (ga_US hA) D x).mp h
        exact ⟨d, hd, h.le⟩
      · exact hP D x h
    refine ⟨_, hE' _ h1, ?_⟩
    have hd' : T (d : E) = 0 := hd
    rw [Submodule.coe_add, map_add, hd', add_zero]
    exact e.symm

lemma orth_ind [IsUltrametricDist K] (hA : IsBallModule K A) {r : ℕ} {e : Fin r → E} (h : OrthonormalFor K A e) :
    Fam (ga K A) (⊤ : Submodule K (Submodule.span K A)) r := by
  classical
  have he : ∀ j, e j ∈ A := fun j => by
    have := (h (Pi.single j 1)).mpr fun i => by
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    simpa [Pi.single_apply, ite_smul] using this
  refine ⟨fun j => ⟨e j, Submodule.subset_span (he j)⟩, fun _ => trivial, fun j => ga_le_one hA (he j), fun c _ hlt j => ?_⟩
  obtain ⟨d, hd, a, ha, e1⟩ := (ga_lt hA _).mp hlt
  rw [Submodule.coe_sum] at e1
  simp only [Submodule.coe_smul] at e1
  by_cases hd0 : d = 0
  · obtain ⟨l, hl⟩ := NormedField.exists_one_lt_norm K
    have h2 := (h (fun j => l * c j)).mp (by
      simp only [mul_smul, ← Finset.smul_sum]
      rw [e1, hd0, zero_smul, smul_zero]; exact hA.1) j
    rw [norm_mul] at h2
    by_contra! h3
    nlinarith
  · have h2 := (h (fun j => d⁻¹ * c j)).mp (by
      simp only [mul_smul, ← Finset.smul_sum]
      rw [e1, inv_smul_smul₀ hd0]; exact ha) j
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hd0), mul_one] at h2
    exact h2.trans_lt hd

lemma ind_orth [IsUltrametricDist K] (hA : IsBallModule K A) (hE : Edged K A) {r : ℕ}
    (h : Fam (ga K A) (⊤ : Submodule K (Submodule.span K A)) r) : ∃ e : Fin r → E, OrthonormalFor K A e := by
  obtain ⟨v, -, h2, h3⟩ := h
  have hU := ga_US hA
  refine ⟨fun j => v j, fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · by_contra! hn
    obtain ⟨j, hj⟩ := hn
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j => ‖c j‖) ⟨j, Finset.mem_univ _⟩
    have hk1 : 1 < ‖c k‖ := hj.trans_le (hk j (Finset.mem_univ _))
    have hk0 : 0 < ‖c k‖ := one_pos.trans hk1
    have h4 := h3 (fun j => (c k)⁻¹ * c j) (fun j => by
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ hk0, mul_one]; exact hk j (Finset.mem_univ _)) (by
      simp only [mul_smul, ← Finset.smul_sum]
      rw [hU.smul, norm_inv, inv_mul_lt_iff₀ hk0, mul_one]
      refine (ga_le_one hA ?_).trans_lt hk1
      rw [Submodule.coe_sum]
      exact hc) k
    rw [inv_mul_cancel₀ (norm_pos_iff.mp hk0), norm_one] at h4
    exact lt_irrefl _ h4
  · have h4 := (edged_iff hA).mp hE (∑ j, c j • v j) (hU.sum_le _ _ zero_le_one fun j _ => by
      rw [hU.smul]; exact mul_le_one₀ (hc j) (hU.nonneg _) (h2 j))
    rwa [Submodule.coe_sum] at h4

/-- The span of the earlier vectors, inside the span of `A`. -/
def fl {n : ℕ} (b : Module.Basis (Fin n) K (Submodule.span K A)) (k : ℕ) : Submodule K (Submodule.span K A) :=
  Submodule.span K {x | ∃ j : Fin n, (j : ℕ) < k ∧ x = b j}

lemma earlier_eq {n : ℕ} (b : Module.Basis (Fin n) K (Submodule.span K A)) (i : Fin n) :
    earlier A b i = (fl b i).map (Submodule.span K A).subtype := by
  rw [earlier, fl, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨b j, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩

/-- Induction along a basis, with the number of its values. -/
lemma basis_ind (hA : IsBallModule K A) {n : ℕ} (b : Module.Basis (Fin n) K (Submodule.span K A))
    (M : Submodule K (Submodule.span K A) → ℕ → Prop) (hM : M ⊥ 0)
    (hs : ∀ (i : Fin n) m, b i ∉ fl b i → M (fl b i) m →
      M (fl b i ⊔ Submodule.span K {b i}) (m + ind (Val K (Q (ga K A) (fl b i) (b i))))) : M ⊤ (count A b) := by
  classical
  let F : ℕ → Submodule K (Submodule.span K A) := fl b
  have h0 : F 0 = ⊥ := by
    have : {x | ∃ j : Fin n, (j : ℕ) < 0 ∧ x = b j} = ∅ := by ext; simp
    simp only [F, fl, this, Submodule.span_empty]
  let P : Fin n → Prop := fun i => Val K (Q (ga K A) (F i) (b i))
  have key : ∀ k, k ≤ n → M (F k) (Finset.univ.filter fun i : Fin n => (i : ℕ) < k ∧ P i).card := by
    intro k
    induction k with
    | zero => intro _; rw [h0]; simpa using hM
    | succ k ih =>
      intro hk
      have hk' : k < n := hk
      have hx : b ⟨k, hk'⟩ ∉ F k := by
        have h1 := b.linearIndependent.notMem_span_image (s := {j : Fin n | (j : ℕ) < k}) (x := ⟨k, hk'⟩) (by simp)
        intro h2
        refine h1 (Submodule.span_mono ?_ h2)
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      have hF : F (k + 1) = F k ⊔ Submodule.span K {b ⟨k, hk'⟩} := by
        change Submodule.span K _ = Submodule.span K _ ⊔ _
        rw [← Submodule.span_union]
        refine congrArg (Submodule.span K) (Set.ext fun x => ?_)
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h | h
          · exact Or.inl ⟨j, h, rfl⟩
          · exact Or.inr (by rw [Set.mem_singleton_iff]; congr 1; exact Fin.ext h)
        · rintro (⟨j, hj, rfl⟩ | h)
          · exact ⟨j, by omega, rfl⟩
          · exact ⟨⟨k, hk'⟩, Nat.lt_succ_self k, h⟩
      have h1 := hs ⟨k, hk'⟩ _ hx (ih hk'.le)
      change M (F k ⊔ Submodule.span K {b ⟨k, hk'⟩}) _ at h1
      rw [← hF] at h1
      have h2 : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k + 1 ∧ P i).card =
          (Finset.univ.filter fun i : Fin n => (i : ℕ) < k ∧ P i).card + ind (P ⟨k, hk'⟩) := by
        by_cases hP : P ⟨k, hk'⟩
        · have : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k + 1 ∧ P i) =
              insert ⟨k, hk'⟩ (Finset.univ.filter fun i : Fin n => (i : ℕ) < k ∧ P i) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            constructor
            · rintro ⟨h3, h4⟩
              by_cases h5 : (i : ℕ) = k
              · exact Or.inl h5
              · exact Or.inr ⟨by omega, h4⟩
            · rintro (h3 | h3)
              · refine ⟨by omega, ?_⟩
                rwa [show i = ⟨k, hk'⟩ from Fin.ext h3]
              · exact ⟨by omega, h3.2⟩
          rw [this, Finset.card_insert_of_notMem (by simp), ind, if_pos hP]
        · have : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k + 1 ∧ P i) =
              (Finset.univ.filter fun i : Fin n => (i : ℕ) < k ∧ P i) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h3, h4⟩
              refine ⟨lt_of_le_of_ne (by omega) fun h5 => hP ?_, h4⟩
              rwa [show i = ⟨k, hk'⟩ from Fin.ext h5] at h4
            · exact fun h3 => ⟨by omega, h3.2⟩
          rw [this, ind, if_neg hP, add_zero]
      rw [h2]
      exact h1
  have h1 : F n = ⊤ := by
    rw [← b.span_eq]
    simp only [F, fl]
    congr 1
    ext x
    exact ⟨fun ⟨j, _, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, j.2, h.symm⟩⟩
  have h2 := key n le_rfl
  rw [h1] at h2
  convert h2 using 1
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Val]
  rw [earlier_eq, dist_eq hA]
  exact (Finset.mem_filter.trans ⟨fun h => h.2.2, fun h => ⟨Finset.mem_univ _, i.2, h⟩⟩).symm

/-- A basis gives a chain with the number of its values. -/
lemma basis_chain (hA : IsBallModule K A) {n : ℕ} (b : Module.Basis (Fin n) K (Submodule.span K A)) :
    Ch (ga K A) (⊤ : Submodule K (Submodule.span K A)) ⊥ (count A b) :=
  basis_ind hA b (fun D m => Ch (ga K A) D ⊥ m) Ch.refl fun i m hx h => by
    simpa using h.trans' (Ch.step (b i) hx Ch.refl)

lemma basis_cha (hA : IsBallModule K A) {n : ℕ} (b : Module.Basis (Fin n) K (Submodule.span K A))
    (H : ∀ (i : Fin n) (c : K), c ≠ 0 → gaugeDist A (earlier A b i) (b i) = ‖c‖ →
      ∃ a ∈ A, ∃ d ∈ earlier A b i, (b i : E) = c • a + d) :
    Cha (ga K A) (⊤ : Submodule K (Submodule.span K A)) ⊥ (count A b) :=
  basis_ind hA b (fun D m => Cha (ga K A) D ⊥ m) Cha.refl fun i m hx h => by
    suffices ha : ∀ c : K, c ≠ 0 → Q (ga K A) (fl b i) (b i) = ‖c‖ → ∃ d ∈ fl b i, ga K A (b i + d) ≤ ‖c‖ by
      simpa using h.trans' (Cha.step (b i) hx ha Cha.refl)
    intro c hc hq
    obtain ⟨a, ha, d, hd, e⟩ := H i c hc (by rw [earlier_eq, dist_eq hA, hq])
    rw [earlier_eq] at hd
    obtain ⟨d, hd, rfl⟩ := hd
    refine ⟨-d, Submodule.neg_mem _ hd, le_of_lt_imp fun r hr => (ga_lt hA _).mpr ⟨c, hr, a, ha, ?_⟩⟩
    rw [Submodule.coe_add, e]
    simp

lemma att_basis (hA : IsBallModule K A) (hE : Edged K A) (hP : Att K (ga K A)) {n : ℕ}
    (b : Module.Basis (Fin n) K (Submodule.span K A)) (i : Fin n) (c : K) (hc : c ≠ 0)
    (h : gaugeDist A (earlier A b i) (b i) = ‖c‖) : ∃ a ∈ A, ∃ d ∈ earlier A b i, (b i : E) = c • a + d := by
  rw [earlier_eq, dist_eq hA] at h
  obtain ⟨d, hd, h1⟩ := hP.smul (ga_US hA) _ _ c hc h
  have hc' := norm_pos_iff.mpr hc
  have h2 : ga K A (c⁻¹ • (b i + d)) ≤ 1 := by
    rw [(ga_US hA).smul, norm_inv, inv_mul_le_iff₀ hc', mul_one]; exact h1
  refine ⟨_, (edged_iff hA).mp hE _ h2, -(d : E), ?_, ?_⟩
  · rw [earlier_eq]
    exact Submodule.neg_mem _ ⟨d, hd, rfl⟩
  · rw [Submodule.coe_smul, smul_inv_smul₀ hc, Submodule.coe_add, add_neg_cancel_right]

end gauge


section products
variable {K : Type} [DenselyNormedField K]

/-- Attained chains are carried along a map that keeps the distances. -/
lemma Cha.push {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] {q : X → ℝ} {p : Y → ℝ}
    (hq : US K q) (hp : US K p) (f : X →ₗ[K] Y) (B : Submodule K Y) (h1 : ∀ x, p (f x) ≤ q x)
    (h2 : ∀ x, ∀ b ∈ B, q x ≤ p (f x + b)) (h3 : ∀ x, f x ∈ B → x = 0) {D' D : Submodule K X} {m : ℕ}
    (h : Cha q D' D m) : Cha p (B ⊔ D'.map f) (B ⊔ D.map f) m := by
  have hQ : ∀ (D : Submodule K X) x, Q p (B ⊔ D.map f) (f x) = Q q D x := fun D x => eq_of_lt_iff fun r => by
    rw [Q_lt hp, Q_lt hq]
    constructor
    · rintro ⟨y, hy, hr⟩
      obtain ⟨b, hb, _, ⟨d, hd, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
      refine ⟨d, hd, (h2 (x + d) b hb).trans_lt ?_⟩
      rwa [map_add, add_assoc, add_comm (f d)]
    · rintro ⟨d, hd, hr⟩
      exact ⟨f d, Submodule.mem_sup_right ⟨d, hd, rfl⟩, by rw [← map_add]; exact (h1 _).trans_lt hr⟩
  induction h with
  | refl => exact Cha.refl
  | @step D m x hx ha _ ih =>
    rw [← hQ D x]
    refine Cha.step (f x) (fun h => ?_) (fun c hc hcx => ?_) ?_
    · obtain ⟨b, hb, _, ⟨d, hd, rfl⟩, e⟩ := Submodule.mem_sup.mp h
      have h4 := h3 (x - d) (by rw [map_sub, ← e, add_sub_cancel_right]; exact hb)
      exact hx (sub_eq_zero.mp h4 ▸ hd)
    · obtain ⟨d, hd, h4⟩ := ha c hc ((hQ D x).symm.trans hcx)
      exact ⟨f d, Submodule.mem_sup_right ⟨d, hd, rfl⟩, by rw [← map_add]; exact (h1 _).trans h4⟩
    · rwa [sup_assoc, ← Set.image_singleton, ← Submodule.map_span, ← Submodule.map_sup]

variable {E F : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] {A : Set E} {B : Set F}

lemma prod_ball (hA : IsBallModule K A) (hB : IsBallModule K B) : IsBallModule K (A ×ˢ B) :=
  ⟨⟨hA.1, hB.1⟩, fun x hx y hy => ⟨hA.2.1 _ hx.1 _ hy.1, hB.2.1 _ hx.2 _ hy.2⟩,
    fun c hc x hx => ⟨hA.2.2 c hc _ hx.1, hB.2.2 c hc _ hx.2⟩⟩

lemma prod_att [IsUltrametricDist K] [FiniteDimensional K E] [FiniteDimensional K F] (hA : IsBallModule K A) (hB : IsBallModule K B)
    (h1 : Att K (ga K A)) (h2 : Att K (ga K B)) : Att K (ga K (A ×ˢ B)) := by
  have hAB := prod_ball hA hB
  have hm1 : ∀ x ∈ Submodule.span K A, (x, (0 : F)) ∈ Submodule.span K (A ×ˢ B) := fun x hx => by
    obtain ⟨c, a, ha, rfl⟩ := span_ball hA hx
    rw [show (c • a, (0 : F)) = c • (a, (0 : F)) by simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ha, hB.1⟩)
  have hm2 : ∀ x ∈ Submodule.span K B, ((0 : E), x) ∈ Submodule.span K (A ×ˢ B) := fun x hx => by
    obtain ⟨c, a, ha, rfl⟩ := span_ball hB hx
    rw [show ((0 : E), c • a) = c • ((0 : E), a) by simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hA.1, ha⟩)
  let i1 : Submodule.span K A →ₗ[K] Submodule.span K (A ×ˢ B) :=
    ((LinearMap.inl K E F).comp (Submodule.span K A).subtype).codRestrict _ fun x => hm1 x x.2
  let i2 : Submodule.span K B →ₗ[K] Submodule.span K (A ×ˢ B) :=
    ((LinearMap.inr K E F).comp (Submodule.span K B).subtype).codRestrict _ fun x => hm2 x x.2
  have e1 : ∀ x, ((i1 x : Submodule.span K (A ×ˢ B)) : E × F) = ((x : E), 0) := fun _ => rfl
  have e2 : ∀ x, ((i2 x : Submodule.span K (A ×ˢ B)) : E × F) = (0, (x : F)) := fun _ => rfl
  obtain ⟨m1, c1⟩ := Ch.exists (K := K) (ga K A) ⊤ (Module.finrank K (Submodule.span K A)) ⊥ bot_le (by simp)
  obtain ⟨m2, c2⟩ := Ch.exists (K := K) (ga K B) ⊤ (Module.finrank K (Submodule.span K B)) ⊥ bot_le (by simp)
  have d1 := (c1.cha (ga_US hA) h1).push (ga_US hA) (ga_US hAB) i1 ⊥ (fun x => le_of_lt_imp fun r hr => by
      obtain ⟨c, hc, a, ha, e⟩ := (ga_lt hA x).mp hr
      exact (ga_lt hAB _).mpr ⟨c, hc, (a, 0), ⟨ha, hB.1⟩, by rw [e1, e]; simp⟩)
    (fun x b hb => le_of_lt_imp fun r hr => by
      obtain ⟨c, hc, a, ha, e⟩ := (ga_lt hAB _).mp hr
      rw [(Submodule.mem_bot K).mp hb, add_zero, e1] at e
      exact (ga_lt hA x).mpr ⟨c, hc, a.1, ha.1, congrArg Prod.fst e⟩)
    (fun x hx => by
      have := congrArg Subtype.val ((Submodule.mem_bot K).mp hx)
      rw [e1] at this
      exact Subtype.ext (congrArg Prod.fst this))
  have d2 := (c2.cha (ga_US hB) h2).push (ga_US hB) (ga_US hAB) i2 ((⊤ : Submodule K _).map i1) (fun x => le_of_lt_imp fun r hr => by
      obtain ⟨c, hc, a, ha, e⟩ := (ga_lt hB x).mp hr
      exact (ga_lt hAB _).mpr ⟨c, hc, (0, a), ⟨hA.1, ha⟩, by rw [e2, e]; simp⟩)
    (fun x b hb => le_of_lt_imp fun r hr => by
      obtain ⟨y, -, rfl⟩ := hb
      obtain ⟨c, hc, a, ha, e⟩ := (ga_lt hAB _).mp hr
      rw [Submodule.coe_add, e1, e2] at e
      exact (ga_lt hB x).mpr ⟨c, hc, a.2, ha.2, by simpa using congrArg Prod.snd e⟩)
    (fun x hx => by
      obtain ⟨y, -, h⟩ := hx
      have := congrArg Subtype.val h
      rw [e1, e2] at this
      exact Subtype.ext (congrArg Prod.snd this).symm)
  rw [Submodule.map_bot, bot_sup_eq, bot_sup_eq] at d1
  rw [Submodule.map_bot, sup_bot_eq] at d2
  have htop : (⊤ : Submodule K _).map i1 ⊔ (⊤ : Submodule K _).map i2 = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨c, a, ha, e⟩ := span_ball hAB x.2
    have : x = i1 (c • ⟨a.1, Submodule.subset_span ha.1⟩) + i2 (c • ⟨a.2, Submodule.subset_span ha.2⟩) := by
      refine Subtype.ext ?_
      rw [Submodule.coe_add, e1, e2, e]
      ext <;> simp
    rw [this]
    exact Submodule.add_mem_sup ⟨_, trivial, rfl⟩ ⟨_, trivial, rfl⟩
  rw [htop] at d2
  have d := d1.trans' d2
  exact (core (ga_US hAB) d.ch).mpr (d.fam_top (ga_US hAB))

lemma prod_edged (hA : IsBallModule K A) (hB : IsBallModule K B) (h1 : Edged K A) (h2 : Edged K B) : Edged K (A ×ˢ B) := by
  refine Set.Subset.antisymm (fun x hx => Set.mem_iInter₂.mpr fun l hl => ?_) fun x hx => ⟨?_, ?_⟩
  · have hl0 : l ≠ 0 := norm_pos_iff.mp (one_pos.trans hl)
    exact (Set.mem_smul_set_iff_inv_smul_mem₀ hl0 _ _).mpr
      ((prod_ball hA hB).2.2 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hl.le) x hx)
  · rw [h1]
    refine Set.mem_iInter₂.mpr fun l hl => ?_
    obtain ⟨y, hy, rfl⟩ := Set.mem_iInter₂.mp hx l hl
    exact ⟨y.1, hy.1, rfl⟩
  · rw [h2]
    refine Set.mem_iInter₂.mpr fun l hl => ?_
    obtain ⟨y, hy, rfl⟩ := Set.mem_iInter₂.mp hx l hl
    exact ⟨y.2, hy.2, rfl⟩

lemma prod_se [IsUltrametricDist K] [FiniteDimensional K E] [FiniteDimensional K F] (hA : IsBallModule K A) (hB : IsBallModule K B) :
    StrictlyEpicompact K (A ×ˢ B) ↔ StrictlyEpicompact K A ∧ StrictlyEpicompact K B := by
  constructor
  · refine fun h => ⟨fun G _ _ _ T => ?_, fun G _ _ _ T => ?_⟩
    · have := h G (T.comp (LinearMap.fst K E F))
      rwa [LinearMap.coe_comp, Set.image_comp, LinearMap.coe_fst, Set.fst_image_prod _ ⟨0, hB.1⟩] at this
    · have := h G (T.comp (LinearMap.snd K E F))
      rwa [LinearMap.coe_comp, Set.image_comp, LinearMap.coe_snd, Set.snd_image_prod ⟨0, hA.1⟩] at this
  · rintro ⟨h1, h2⟩
    obtain ⟨h1, h1'⟩ := (se_iff hA).mp h1
    obtain ⟨h2, h2'⟩ := (se_iff hB).mp h2
    exact (se_iff (prod_ball hA hB)).mpr ⟨prod_edged hA hB h1 h2, prod_att hA hB h1' h2'⟩
end products


theorem final (K : Type) [DenselyNormedField K] [IsUltrametricDist K] :
    (∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] (A : Set E), IsBallModule K A →
      (∀ (n : ℕ) (b : Module.Basis (Fin n) K (Submodule.span K A)),
        (StrictlyEpicompact K A ↔ Edged K A ∧ ∃ e : Fin (count A b) → E, OrthonormalFor K A e) ∧
        (StrictlyEpicompact K A ↔ Edged K A ∧ ∀ (i : Fin n) (c : K), c ≠ 0 → gaugeDist A (earlier A b i) (b i) = ‖c‖ →
          ∃ a ∈ A, ∃ d ∈ earlier A b i, (b i : E) = c • a + d) ∧
        ∀ (r : ℕ) (e : Fin r → E), OrthonormalFor K A e → r ≤ count A b) ∧
      (∀ (n m : ℕ) (b : Module.Basis (Fin n) K (Submodule.span K A)) (b' : Module.Basis (Fin m) K (Submodule.span K A)),
        count A b = count A b') ∧
      (SphericallyComplete K → Edged K A → StrictlyEpicompact K A)) ∧
    (∀ (E F : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] [AddCommGroup F] [Module K F]
      [FiniteDimensional K F] (A : Set E) (B : Set F), IsBallModule K A → IsBallModule K B →
      (StrictlyEpicompact K (A ×ˢ B) ↔ StrictlyEpicompact K A ∧ StrictlyEpicompact K B)) ∧
    (CompleteSpace K → ¬ SphericallyComplete K → ∃ A : Set (K × K), IsBallModule K A ∧ Bornology.IsBounded A ∧
      Submodule.span K A = ⊤ ∧ Edged K A ∧ ¬ StrictlyEpicompact K A) := by
  refine ⟨fun E _ _ _ A hA => ⟨fun n b => ⟨?_, ?_, fun r e he => ?_⟩, fun n m b b' => ?_, fun hK hE => ?_⟩,
    fun E F _ _ _ _ _ _ A B hA hB => prod_se hA hB, fun _ hK => nonsph hK⟩
  · rw [se_iff hA, core (ga_US hA) (basis_chain hA b)]
    exact ⟨fun h => ⟨h.1, ind_orth hA h.1 h.2⟩, fun ⟨h, e, he⟩ => ⟨h, orth_ind hA he⟩⟩
  · rw [se_iff hA]
    exact ⟨fun h => ⟨h.1, att_basis hA h.1 h.2 b⟩, fun h => ⟨h.1,
      (core (ga_US hA) (basis_chain hA b)).mpr ((basis_cha hA b h.2).fam_top (ga_US hA))⟩⟩
  · exact (basis_chain hA b).fam_le_bot (ga_US hA) (orth_ind hA he)
  · exact Ch.unique (ga_US hA) (Module.finrank K (Submodule.span K A)) ⊥ (by simp) _ _ (basis_chain hA b) (basis_chain hA b')
  · exact (se_iff hA).mpr ⟨hE, sph_att hK (ga_US hA)⟩

end OMA.EC


theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385_c2.main :=
  fun K _ _ => OMA.EC.final K
