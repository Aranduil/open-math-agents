import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1_H2

noncomputable section

open Finset Matrix
open Fintype (card)

section
variable {Q : Type} [Fintype Q] [DecidableEq Q]

abbrev Mat (Q : Type) := Matrix Q Q ℝ

def tailCoeff (B : Mat Q) (i : ℕ) : ℝ :=
  ∑ j ∈ range (card Q + 1), if i < j then B.charpoly.coeff j else 0

def PositiveTails (B : Mat Q) : Prop := ∀ i < card Q, 0 < tailCoeff B i

lemma stable {B : Mat Q} (hb : PositiveTails B) (A : Mat Q) :
    ∃ t : ℝ, 0 < t ∧ PositiveTails (B + t • A) := by
  let P : Matrix Q Q (Polynomial ℝ) :=
    Matrix.of fun i j => Polynomial.C (B i j) + Polynomial.X * Polynomial.C (A i j)
  have hcoeff (i : ℕ) :
      Continuous (fun t : ℝ => (B + t • A).charpoly.coeff i) := by
    convert (P.charpoly.coeff i).continuous using 1
    funext t
    have hp : B + t • A = P.map (Polynomial.evalRingHom t) := by
      ext j k
      simp [P]
      exact mul_comm _ _
    rw [hp, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  have hcont (i : ℕ) : Continuous (fun t : ℝ => tailCoeff (B + t • A) i) :=
    continuous_finsetSum _ fun j _ => by
      by_cases hij : i < j <;> simp [hij, hcoeff, continuous_const]
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), PositiveTails (B + t • A) := by
    simp only [PositiveTails, ← mem_range, Filter.eventually_all_finset]
    intro i hi
    exact (hcont i).continuousWithinAt.eventually
      (lt_mem_nhds (by simpa using hb i (mem_range.mp hi)))
  exact (eventually_mem_nhdsWithin.and hev).exists

lemma char_at (B : Mat Q) (x : Q → ℝ) (q : Q) :
    ∑ j ∈ range (card Q + 1), B.charpoly.coeff j * ((B ^ j) *ᵥ x) q = 0 := by
  have h := B.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, B.charpoly_natDegree_eq_dim] at h
  simpa [sum_mulVec, smul_mulVec] using congr_fun (congrArg (· *ᵥ x) h) q

def mass (x : Q → ℝ) := ∑ q, x q

lemma tail_identity (B : Mat Q) (x : Q → ℝ) (hx : mass x = 0) (d : ℕ → ℝ)
    (hd : ∀ i, mass ((B ^ (i + 1)) *ᵥ x) = mass ((B ^ i) *ᵥ x) + d i) :
    ∑ i ∈ range (card Q), tailCoeff B i * d i = 0 := by
  have step (j : ℕ) : mass ((B ^ j) *ᵥ x) = ∑ i ∈ range j, d i := by
    induction j <;> simp [*, sum_range_succ]
  have ch : ∑ j ∈ range (card Q + 1), B.charpoly.coeff j * mass ((B ^ j) *ᵥ x) = 0 := by
    simp only [mass, Finset.mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun q _ => char_at B x q
  rw [← ch]
  simp only [tailCoeff, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have h : (range (card Q)).filter (· < j) = range j := by
    ext
    simp at hj ⊢
    omega
  rw [← sum_filter, h, step, Finset.mul_sum]

def track : List (Q → Q) → Q → Q
  | [] => id
  | f :: w => track w ∘ f

def letter (f : Q → Q) : Mat Q :=
  Matrix.of fun i j => if f i = j then 1 else 0

lemma letter_act (f : Q → Q) (x : Q → ℝ) : letter f *ᵥ x = x ∘ f := by
  ext i
  simp [Matrix.mulVec, dotProduct, letter]

def valid (L : Finset (Q → Q)) (w : List (Q → Q)) : Prop :=
  ∀ f ∈ w, f ∈ L

lemma valid_cons {L : Finset (Q → Q)} {w : List (Q → Q)} {f : Q → Q} :
    valid L (f :: w) ↔ f ∈ L ∧ valid L w := by simp [valid]

def Compatible (L : Finset (Q → Q)) (B : Mat Q) : Prop :=
  ∀ (x : Q → ℝ) (f : Q → Q),
    (∀ g ∈ L, 0 ≤ mass (x ∘ g ∘ f)) → 0 ≤ mass ((B *ᵥ x) ∘ f)

def allLetters (L : Finset (Q → Q)) : Mat Q := ∑ g ∈ L, letter g

lemma mass_perturb (L : Finset (Q → Q)) (B : Mat Q) (t : ℝ)
    (f : Q → Q) (x : Q → ℝ) :
    mass (((B + t • allLetters L) *ᵥ x) ∘ f) =
      mass ((B *ᵥ x) ∘ f) + t * ∑ g ∈ L, mass (x ∘ g ∘ f) := by
  simp only [mass, allLetters, add_mulVec, smul_mulVec, sum_mulVec,
    Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    letter_act, sum_add_distrib, ← mul_sum]
  congr 2
  exact sum_comm

lemma reflect_empty {L : Finset (Q → Q)} {B : Mat Q} (hb : Compatible L B)
    {t : ℝ} (ht : 0 < t) (x : Q → ℝ) (i : ℕ) (f : Q → Q)
    (h : ∀ w, valid L w → w.length = i → 0 ≤ mass (x ∘ track w ∘ f)) :
    0 ≤ mass ((((B + t • allLetters L) ^ i) *ᵥ x) ∘ f) ∧
      (mass ((((B + t • allLetters L) ^ i) *ᵥ x) ∘ f) = 0 →
        ∀ w, valid L w → w.length = i → mass (x ∘ track w ∘ f) = 0) := by
  induction i generalizing f with
  | zero =>
    rw [pow_zero, one_mulVec]
    refine ⟨h [] (by simp [valid]) rfl, fun hx w _ hw => ?_⟩
    rw [List.length_eq_zero_iff.mp hw]
    exact hx
  | succ i ih =>
    let y := ((B + t • allLetters L) ^ i) *ᵥ x
    have hr (g) (hg : g ∈ L) := ih (g ∘ f) fun w hw hlen =>
      h (g :: w) (valid_cons.mpr ⟨hg, hw⟩) (by simp [hlen])
    have hn : ∀ g ∈ L, 0 ≤ mass (y ∘ g ∘ f) := fun g hg => (hr g hg).1
    have hu := hb y f hn
    rw [pow_succ', ← mulVec_mulVec, mass_perturb]
    refine ⟨add_nonneg hu (mul_nonneg ht.le (sum_nonneg hn)), fun he w hw hlen => ?_⟩
    have hz : ∑ g ∈ L, mass (y ∘ g ∘ f) = 0 := by nlinarith [sum_nonneg hn]
    cases w with
    | nil => simp at hlen
    | cons g w =>
      obtain ⟨hg, hw⟩ := valid_cons.mp hw
      exact (hr g hg).2 ((sum_eq_zero_iff_of_nonneg hn).mp hz g hg) w hw
        (Nat.succ.inj hlen)

lemma equal_short {L : Finset (Q → Q)} {B : Mat Q} (hb : Compatible L B)
    (htail : PositiveTails B) (hstat : ∀ y, mass (B *ᵥ y) = mass y)
    (x : Q → ℝ) (hx : mass x = 0)
    (h : ∀ w, valid L w → w.length ≤ card Q → 0 ≤ mass (x ∘ track w)) :
    ∀ w, valid L w → w.length ≤ card Q → mass (x ∘ track w) = 0 := by
  obtain ⟨t, ht, hp⟩ := stable htail (allLetters L)
  let P := B + t • allLetters L
  let d (i : ℕ) := mass ((P ^ (i + 1)) *ᵥ x) - mass ((P ^ i) *ᵥ x)
  have hd (i : ℕ) : mass ((P ^ (i + 1)) *ᵥ x) = mass ((P ^ i) *ᵥ x) + d i := by
    simp [d]
  have hn (i : ℕ) (hi : i ∈ range (card Q)) : 0 ≤ d i := by
    have hstep (g : Q → Q) (hg : g ∈ L) : 0 ≤ mass (((P ^ i) *ᵥ x) ∘ g) :=
      (reflect_empty hb ht x i g fun w hw hlen =>
        h (g :: w) (valid_cons.mpr ⟨hg, hw⟩) (by
          simp at hi ⊢
          omega)).1
    have hu := mass_perturb L B t id ((P ^ i) *ᵥ x)
    simp only [Function.comp_id, hstat] at hu
    unfold d
    rw [pow_succ', ← mulVec_mulVec, show mass (P *ᵥ ((P ^ i) *ᵥ x)) = _ from hu,
      add_sub_cancel_left]
    exact mul_nonneg ht.le (sum_nonneg hstep)
  have hz (i : ℕ) (hi : i < card Q) : d i = 0 := by
    have hm : ∀ j ∈ range (card Q), 0 ≤ tailCoeff P j * d j :=
      fun j hj => mul_nonneg (hp j (mem_range.mp hj)).le (hn j hj)
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hm).mp (tail_identity P x hx d hd) i
      (mem_range.mpr hi))).resolve_left (hp i hi).ne'
  have hy (i : ℕ) (hi : i ≤ card Q) : mass ((P ^ i) *ᵥ x) = 0 := by
    induction i with
    | zero => simpa using hx
    | succ i ih => rw [hd, hz _ hi, ih (by omega), add_zero]
  intro w hw hl
  exact (reflect_empty hb ht x w.length id fun v hv hvlen => h v hv (hvlen ▸ hl)).2
    (hy w.length hl) w hw rfl

lemma all_equal {L : Finset (Q → Q)} (x : Q → ℝ)
    (h : ∀ w, valid L w → w.length ≤ card Q → mass (x ∘ track w) = 0) :
    ∀ w, valid L w → mass (x ∘ track w) = 0 := by
  let V (k : ℕ) : Submodule ℝ (Q → ℝ) :=
    Submodule.span ℝ {y | ∃ w, valid L w ∧ w.length ≤ k ∧ y = x ∘ track w}
  have gen (w) (hw : valid L w) {k} (hk : w.length ≤ k) : x ∘ track w ∈ V k :=
    Submodule.subset_span ⟨w, hw, hk, rfl⟩
  have eq : ∃ i ≤ card Q, V (i + 1) ≤ V i := by
    by_contra! bad
    have hd (i) (hi : i ≤ card Q + 1) : i ≤ Module.finrank ℝ (V i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hs : V i < V (i + 1) := lt_of_le_not_ge (Submodule.span_mono
          fun _ ⟨w, hw, hl, e⟩ => ⟨w, hw, hl.trans i.le_succ, e⟩) (bad i (by omega))
        exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hs)
    have hl := (hd _ le_rfl).trans (Submodule.finrank_le _)
    rw [Module.finrank_pi] at hl
    omega
  obtain ⟨i, hi, he⟩ := eq
  have closed {f} (hf : f ∈ L) : V i ≤ (V i).comap (LinearMap.funLeft ℝ ℝ f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, hl, rfl⟩
    exact he (gen (f :: w) (valid_cons.mpr ⟨hf, hw⟩) (by simp [hl]))
  have all (w) (hw : valid L w) : x ∘ track w ∈ V i := by
    induction w with
    | nil => exact gen [] hw (Nat.zero_le _)
    | cons f w ih =>
      obtain ⟨hf, hw⟩ := valid_cons.mp hw
      exact closed hf (ih hw)
  have sub : V i ≤ LinearMap.ker (∑ i : Q, LinearMap.proj i : (Q → ℝ) →ₗ[ℝ] ℝ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, hl, rfl⟩
    simpa [mass] using h w hw (hl.trans hi)
  intro w hw
  simpa [mass] using sub (all w hw)

def Sync (L : Finset (Q → Q)) : Prop :=
  ∃ w, valid L w ∧ ∃ q, ∀ i, track w i = q

def back (f : Q → Q) (S : Finset Q) : Finset Q :=
  univ.filter fun i => f i ∈ S

def deficit (S : Finset Q) (q : Q) : ℝ :=
  S.card - (if q ∈ S then (card Q : ℝ) else 0)

lemma mass_back (f : Q → Q) (S : Finset Q) :
    mass (deficit S ∘ f) = card Q * ((S.card : ℝ) - (back f S).card) := by
  simp only [mass, deficit, Function.comp_apply, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← sum_filter, back]
  ring

theorem spectral_expansion {L : Finset (Q → Q)} {B : Mat Q}
    (hb : Compatible L B) (htail : PositiveTails B)
    (hstat : ∀ y, mass (B *ᵥ y) = mass y)
    (hr : Sync L) {S : Finset Q} (hS : 0 < S.card) (hSn : S.card < card Q) :
    ∃ w, valid L w ∧ w.length ≤ card Q ∧ S.card < (back (track w) S).card := by
  by_contra! hall
  have hn : (0 : ℝ) < card Q := mod_cast hS.trans hSn
  have hx : mass (deficit S) = 0 := by
    simpa [back] using mass_back id S
  have h (w) (hw : valid L w) (hl : w.length ≤ card Q) : 0 ≤ mass (deficit S ∘ track w) := by
    rw [mass_back]
    exact mul_nonneg hn.le (sub_nonneg.mpr (mod_cast hall w hw hl))
  obtain ⟨w, hw, q, hq⟩ := hr
  have hz := all_equal (deficit S) (equal_short hb htail hstat _ hx h) w hw
  rw [mass_back] at hz
  have he : S.card = (back (track w) S).card := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn.ne')
  by_cases hm : q ∈ S <;> simp [back, hq, hm] at he <;> simp [he] at hS hSn

lemma track_append (u v : List (Q → Q)) : track (u ++ v) = track v ∘ track u := by
  induction u <;> simp [track, *, Function.comp_assoc]

theorem spectral_bound {L : Finset (Q → Q)} {B : Mat Q} (hn : 2 ≤ card Q)
    (hb : Compatible L B) (htail : PositiveTails B)
    (hstat : ∀ y, mass (B *ᵥ y) = mass y) (hr : Sync L) :
    ∃ w, valid L w ∧ w.length ≤ (card Q - 1) ^ 2 ∧ ∃ q, ∀ i, track w i = q := by
  have expand (k : ℕ) (S : Finset Q) (hs : 0 < S.card) (hc : card Q ≤ S.card + k) :
      ∃ u, valid L u ∧ u.length ≤ k * card Q ∧ ∀ i, track u i ∈ S := by
    induction k generalizing S with
    | zero =>
      exact ⟨[], by simp [valid], by simp,
        by simp [track, eq_univ_of_card S (le_antisymm S.card_le_univ hc)]⟩
    | succ k ih =>
      by_cases hlt : S.card < card Q
      · obtain ⟨w, hw, hl, hg⟩ := spectral_expansion hb htail hstat hr hs hlt
        obtain ⟨u, hu, hk, hc'⟩ := ih _ (hs.trans hg) (by omega)
        exact ⟨u ++ w, List.forall_mem_append.mpr ⟨hu, hw⟩, by
          simp
          linarith, fun i => by simpa [track_append, back] using hc' i⟩
      · obtain ⟨u, hu, hk, hc'⟩ := ih S hs (by omega)
        exact ⟨u, hu, by linarith, hc'⟩
  have pair : ∃ f ∈ L, ∃ q, 1 < (back f {q}).card := by
    obtain ⟨w, hw, q, hq⟩ := hr
    have hi : ∃ f ∈ L, ¬ Function.Injective f := by
      by_contra! hin
      have hinj : Function.Injective (track w) := by
        clear hq
        induction w with
        | nil => exact Function.injective_id
        | cons f w ih =>
          obtain ⟨hf, hw⟩ := valid_cons.mp hw
          exact (ih hw).comp (hin f hf)
      obtain ⟨a, b, hne⟩ := Fintype.one_lt_card_iff.mp hn
      exact hne (hinj ((hq a).trans (hq b).symm))
    obtain ⟨f, hf, hnot⟩ := hi
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hnot
    exact ⟨f, hf, f a, one_lt_card.mpr ⟨a, by simp [back], b, by simp [back, hab], hne⟩⟩
  obtain ⟨f, hf, q, hq⟩ := pair
  obtain ⟨w, hw, hl, hg⟩ := expand (card Q - 2) _ (by omega : 0 < (back f {q}).card) (by omega)
  refine ⟨w ++ [f], List.forall_mem_append.mpr ⟨hw, by simpa⟩, ?_, q, fun i => by
    simpa [track_append, track, back] using hg i⟩
  obtain ⟨m, hm⟩ : ∃ m, card Q = m + 2 := ⟨card Q - 2, by omega⟩
  simp [hm] at hl ⊢
  nlinarith

lemma power_act (g : Equiv.Perm Q) (i : ℕ) (x : Q → ℝ) (q : Q) :
    (((letter g) ^ i) *ᵥ x) q = x ((g ^ i) q) := by
  induction i generalizing q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← mulVec_mulVec, letter_act, pow_succ]
    exact ih _

lemma cycle_test (hn : 0 < card Q) (g : Equiv.Perm Q) (hc : g.IsCycle)
    (hs : g.support = univ) : PositiveTails (letter g) := by
  let B := letter g
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp hn
  have horder : orderOf g = card Q := by rw [hc.orderOf, hs, card_univ]
  have hfix : g q ≠ q := Equiv.Perm.mem_support.mp (by simp [hs])
  have inj {i j} (hi : i < card Q) (hj : j < card Q) (e : (g ^ i) q = (g ^ j) q) : i = j :=
    pow_injOn_Iio_orderOf (hi.trans_eq horder.symm) (hj.trans_eq horder.symm)
      (hc.pow_eq_pow_iff.mpr ⟨q, hfix, e⟩)
  have zero (i : ℕ) (hi : 0 < i) (hi' : i < card Q) : B.charpoly.coeff i = 0 := by
    let x : Q → ℝ := fun r => if r = (g ^ i) q then 1 else 0
    have hh := char_at B x q
    rw [sum_range_succ, sum_eq_single_of_mem i (mem_range.mpr hi')] at hh
    · have hgi : q ≠ (g ^ i) q := fun h => hi.ne (inj hn hi' h)
      have hgn : g ^ card Q = 1 := horder ▸ pow_orderOf_eq_one g
      simpa [B, power_act, hgn, x, hgi] using hh
    · intro j hj hne
      have hd : (g ^ j) q ≠ (g ^ i) q := fun h => hne (inj (mem_range.mp hj) hi' h)
      simp [B, power_act, x, hd]
  have top : B.charpoly.coeff (card Q) = 1 := by
    simpa using B.charpoly_monic.coeff_natDegree
  intro i hi
  have hu : ∑ j ∈ range (card Q), (if i < j then B.charpoly.coeff j else 0) = 0 :=
    sum_eq_zero fun j hj => ite_eq_right_iff.mpr fun _ => zero j (by omega) (mem_range.mp hj)
  change 0 < tailCoeff B i
  rw [tailCoeff, sum_range_succ, if_pos hi, top, hu]
  norm_num

lemma bellman (hn : 2 ≤ card Q) (h : Finset Q → ℕ)
    (hz : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (hd : ∀ S, 1 < S.card → ∃ f : Q → Q, (∀ T, h T ≤ h (T.image f) + 1) ∧
      h (S.image f) < h S)
    (g : Equiv.Perm Q) (hc : g.IsCycle) (hs : g.support = univ)
    (hg : ∀ T, h T ≤ h (T.image g) + 1) : h univ ≤ (card Q - 1) ^ 2 := by
  classical
  let L := univ.filter (fun f : Q → Q => ∀ T, h T ≤ h (T.image f) + 1)
  have reset (S : Finset Q) : ∃ w, valid L w ∧ (S.image (track w)).card ≤ 1 := by
    induction S using (measure h).wf.induction with
    | _ S ih =>
      by_cases hS : 1 < S.card
      · obtain ⟨f, hf, hlt⟩ := hd S hS
        obtain ⟨w, hw, hs'⟩ := ih (S.image f) hlt
        exact ⟨f :: w, valid_cons.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf⟩, hw⟩,
          by simpa [track, image_image] using hs'⟩
      · exact ⟨[], by simp [valid], by simpa [track] using not_lt.mp hS⟩
  have low (w) (hw : valid L w) (S) : h S ≤ h (S.image (track w)) + w.length := by
    induction w generalizing S with
    | nil => simp [track]
    | cons f w ih =>
      obtain ⟨hf, hw⟩ := valid_cons.mp hw
      have h₁ := (mem_filter.mp hf).2 S
      have h₂ := ih hw (S.image f)
      rw [track, ← image_image, List.length_cons]
      omega
  have gmem : ⇑g ∈ L := mem_filter.mpr ⟨mem_univ _, hg⟩
  obtain ⟨v, hv, hc'⟩ := reset univ
  obtain ⟨a⟩ : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w, hw, hl, q, hq⟩ := spectral_bound (L := L) (B := letter g) hn
    (fun x f hx => by
      rw [letter_act]
      exact hx _ gmem)
    (cycle_test (by omega) g hc hs)
    (fun y => by
      rw [mass, letter_act]
      exact Equiv.sum_comp g y)
    ⟨v, hv, track v a, fun i => card_le_one.mp hc' _ (mem_image_of_mem _ (mem_univ i))
      _ (mem_image_of_mem _ (mem_univ a))⟩
  have h₀ : h (univ.image (track w)) = 0 := (hz _).mpr (card_le_one.mpr (by simp [hq]))
  have hu := low w hw univ
  omega

end

end

end OMA.P_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro Q _ _ hn g zero _ _ _ down ⟨σ, hσc, hσs, hσA⟩
  exact OMA.P_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1_H2.bellman (by omega) g zero
    down σ hσc hσs hσA
