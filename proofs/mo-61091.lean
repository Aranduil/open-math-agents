import OMAStatements.S_mo_61091
import Mathlib

open OMA.S_mo_61091
namespace LabelTest

abbrev Base := FreeGroup Bool
abbrev Labels := Finset Base
abbrev Requests := ℕ × Labels

def Separate (c : Con Base) (s : Labels) : Prop :=
  Set.InjOn c.mk' (s : Set Base)

def Loads (s : Labels) (D : ℕ) (r : Base → Base → Bool) : Prop :=
  ∀ x, (s.filter fun a => r x a = true).card ≤ D ∧
    (s.filter fun a => r (x * a⁻¹) a = false).card ≤ D

def Fits (c : Con Base) (s : Labels) (D : ℕ) : Prop :=
  ∃ r : Base → Base → Bool, (∀ x y, c x y → r x = r y) ∧ Loads s D r

def width (i : ℕ) : ℕ := 2 ^ (2 * i + 4)
def sizeAt (i : ℕ) : ℕ := 2 ^ (8 * i + 15)

def Supply (c : Con Base) : Prop :=
  ∀ i, ∃ s : Labels, s.card = sizeAt i ∧ Separate c s ∧ Fits c s (width i + 2)

def Scarce (c : Con Base) : Prop :=
  ∀ D : ℕ, ∃ M : ℕ, ∀ s : Labels, M ≤ s.card → Separate c s → ¬ Fits c s D

abbrev Word := List (Base × Bool)

def readLetters (w : Word) : Base :=
  (w.map fun a => if a.2 then a.1 else a.1⁻¹).prod

def Good (s : Labels) (B : Finset Word) (w : Word) : Prop :=
  (∀ a ∈ w, a.1 ∈ s) ∧ FreeGroup.IsReduced w ∧ ∀ v ∈ B, ¬ List.IsInfix v w

def Protected (c : Con Base) (i : ℕ) (s : Labels) : Prop :=
  s.card = sizeAt i ∧ Separate c s ∧ ∃ B : Finset Word,
    (∑ v ∈ B, (width i : ℝ) / (width i : ℝ) ^ v.length) < 1 ∧
    Set.InjOn (fun w => c.mk' (readLetters w)) {w | Good s B w} ∧
    ∃ k : ℕ, ∀ w, Good s B w → ∀ x : Base, c x (readLetters w) →
      w.length ≤ k * (x.toWord.length + 1)

noncomputable def wordDist (c : Con Base) (x y : Base) : ℕ :=
  sInf {n | ∃ z : Base, c (x * z) y ∧ z.toWord.length = n}

def Stage (c : Con Base) (p : Finset Requests) : Prop :=
  (∃ x y : Base, ¬ c (x * y) (y * x)) ∧
  (∀ x : Base, ∀ n : ℕ, 0 < n → c (x ^ n) 1 → c x 1) ∧
  (∃ δ : ℕ, ∀ x y z w, wordDist c x y + wordDist c z w ≤
    max (wordDist c x z + wordDist c y w) (wordDist c x w + wordDist c y z) + δ) ∧
  ∀ a ∈ p, Protected c a.1 a.2

abbrev Letter := Base × Bool

noncomputable def charge (i : ℕ) (v : Word) : ℝ :=
  (width i : ℝ) / (width i : ℝ)^v.length

noncomputable def mass (i : ℕ) (B : Finset Word) : ℝ := ∑ v ∈ B, charge i v

def bucket (C : Finset Word) (a : Letter) := C.filter fun v => v.getLast? = some a

def updateWords (B C : Finset Word) (a : Letter) :=
  B ∪ (bucket C a).image List.dropLast

theorem width_ge (i : ℕ) : 2 ≤ width i := by
  unfold width
  exact Nat.le_self_pow (by omega) 2

theorem charge_nn (i : ℕ) (w : Word) : 0 ≤ charge i w := by
  unfold charge
  positivity

theorem bucket_total (i : ℕ) (C : Finset Word) (t : Finset Letter) :
    (∑ a ∈ t, mass i (bucket C a)) ≤ mass i C := by
  unfold mass bucket
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  cases w.getLast? with
  | none => simpa using charge_nn i w
  | some a =>
    by_cases ha : a ∈ t
    · simp [ha]
    · simp [ha, charge_nn]

theorem update_bound (i : ℕ) (B C : Finset Word) (a : Letter) :
    mass i (updateWords B C a) ≤ mass i B + (width i : ℝ) * mass i (bucket C a) := by
  have key (v : Word) (hv : v ∈ bucket C a) : v.dropLast ++ [a] = v :=
    List.dropLast_append_getLast? a (Finset.mem_filter.mp hv).2
  have hinj : Set.InjOn List.dropLast (bucket C a : Set Word) := by
    intro v hv w hw heq
    exact (key v hv).symm.trans ((congrArg (fun z => z ++ [a]) heq).trans (key w hw))
  have hshift : mass i ((bucket C a).image List.dropLast) =
      (width i : ℝ) * mass i (bucket C a) := by
    unfold mass
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hl : w.length = w.dropLast.length + 1 := by
      simpa only [List.length_append, List.length_cons, List.length_nil] using
        congrArg List.length (key w hw).symm
    have hb : (0:ℝ) < width i := by exact_mod_cast (show 0 < width i by have := width_ge i; omega)
    unfold charge
    rw [hl, pow_succ]
    field_simp
  rw [← hshift]
  unfold mass updateWords
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => charge_nn _ _)

theorem cheap_letter (i : ℕ) (B C : Finset Word) (hb : mass i B < 1)
    (hc : mass i C < width i) (t : Finset Letter) (ht : width i + 2 ≤ t.card) :
    ∃ a ∈ t, mass i (updateWords B C a) < width i := by
  have h2 : (2:ℝ) ≤ width i := by exact_mod_cast width_ge i
  by_contra! hn
  have hle : ∑ _ ∈ t, ((width i : ℝ) - 1) ≤
      ∑ a ∈ t, ((width i : ℝ) * mass i (bucket C a)) := by
    refine Finset.sum_le_sum fun a ha => ?_
    linarith [update_bound i B C a, hn a ha]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hle
  have hlt := (bucket_total i C t).trans_lt hc
  have ht' : (width i : ℝ) + 2 ≤ t.card := by exact_mod_cast ht
  nlinarith

def Pending (B C : Finset Word) (w : Word) : Prop :=
  ∀ p q z : Word, p ++ q ∈ B → w = q ++ z → p ∈ C

theorem update_pending {B C : Finset Word} {w : Word} (h : Pending B C w) (a : Letter) :
    Pending B (updateWords B C a) (a::w) := by
  intro p q z hq he
  apply Finset.mem_union.mpr
  cases q with
  | nil => left; simpa using hq
  | cons b q =>
    have hew : w = q ++ z := (List.cons.inj he).2
    have hab : a = b := (List.cons.inj he).1
    subst b
    right
    have hc := h (p ++ [a]) q z (by simpa using hq) hew
    have hlast : (p ++ [a]).getLast? = some a := by simp
    refine Finset.mem_image.mpr ⟨p ++ [a], Finset.mem_filter.mpr ⟨hc,hlast⟩, ?_⟩
    exact (List.append_cancel_right (List.dropLast_append_getLast? a hlast))

theorem no_empty {i : ℕ} {B : Finset Word} (h : mass i B < width i) : [] ∉ B := by
  intro hm
  have hl := Finset.single_le_sum (f := charge i) (fun w _ => charge_nn i w) hm
  exact (not_le_of_gt h) (by simpa [charge,mass] using hl)

theorem update_good {i : ℕ} {s : Labels} {B C : Finset Word} {w : Word} {a : Letter}
    (hg : Good s B w) (ha : a.1 ∈ s) (hr : FreeGroup.IsReduced (a::w))
    (hp : Pending B C (a::w)) (hc : mass i C < width i) : Good s B (a::w) := by
  refine ⟨?_, hr, ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · exact ha
    · exact hg.1 b h
  · rintro v hv ⟨l,r,he⟩
    cases l with
    | nil => exact no_empty hc (hp [] v r hv (by simpa using he.symm))
    | cons b l => exact hg.2.2 v hv ⟨l,r,(List.cons.inj he).2⟩

noncomputable section
open Classical

def value (a : Letter) : Base := if a.2 then a.1 else a.1⁻¹

def links (c : Con Base) (s : Labels) (T : Finset c.Quotient) (x : c.Quotient) :=
  (s ×ˢ (Finset.univ : Finset Bool)).filter fun a => c.mk' (value a) * x ∈ T

theorem reduced_choices (t : Finset Letter) (w : Word) (hw : FreeGroup.IsReduced w) :
    ∃ u : Finset Letter, u ⊆ t ∧ t.card ≤ u.card + 1 ∧
      ∀ a ∈ u, FreeGroup.IsReduced (a::w) := by
  cases w with
  | nil =>
    refine ⟨t, le_rfl, by omega, ?_⟩
    intro a ha
    simp [FreeGroup.IsReduced]
  | cons b w =>
    let z : Letter := (b.1, !b.2)
    refine ⟨t.erase z, Finset.erase_subset _ _, ?_, ?_⟩
    · by_cases hz : z ∈ t
      · exact (Finset.card_erase_add_one hz).ge
      · rw [Finset.erase_eq_of_notMem hz]; omega
    · intro a ha
      refine FreeGroup.isReduced_cons_cons.mpr ⟨?_, hw⟩
      have he := (Finset.mem_erase.mp ha).1
      unfold z at he
      cases a with
      | mk a α =>
        cases b with
        | mk b β =>
          cases α <;> cases β <;> simp_all

theorem lowVertex {c : Con Base} {i : ℕ} {s : Labels} (h : Protected c i s)
    (T : Finset c.Quotient) (hT : T.Nonempty) :
    ∃ x ∈ T, (links c s T x).card ≤ width i + 2 := by
  obtain ⟨_,_,B,hb,hinj,_⟩ := h
  change mass i B < 1 at hb
  by_contra! hn
  obtain ⟨x,hx⟩ := hT
  have steps : ∀ n : ℕ, ∃ w : Word, w.length = n ∧ Good s B w ∧
      c.mk' (readLetters w) * x ∈ T ∧
      ∃ C : Finset Word, Pending B C w ∧ mass i C < width i := by
    intro n
    induction n with
    | zero =>
      have h2 : (2:ℝ) ≤ width i := by exact_mod_cast width_ge i
      have hc : mass i B < width i := by linarith
      refine ⟨[],rfl,⟨by simp,by simp [FreeGroup.IsReduced],?_⟩,
        by simpa [readLetters] using hx,B,?_,hc⟩
      · rintro v hv ⟨l,r,he⟩
        simp at he
        exact no_empty hc (he.2.1 ▸ hv)
      · intro p q z hp he
        have hq : q = [] := (List.append_eq_nil_iff.mp he.symm).1
        simpa [hq] using hp
    | succ n ih =>
      obtain ⟨w,hl,hg,ht,C,hp,hc⟩ := ih
      obtain ⟨u,hu,hu',hr⟩ := reduced_choices (links c s T (c.mk' (readLetters w) * x)) w hg.2.1
      have hsize := hn _ ht
      obtain ⟨a,ha,ha'⟩ := cheap_letter i B C hb hc u (by omega)
      obtain ⟨hs,ht'⟩ := Finset.mem_filter.mp (hu ha)
      have hp' := update_pending hp a
      refine ⟨a::w, by simp [hl], update_good hg (Finset.mem_product.mp hs).1
        (hr a ha) hp' ha', ?_, _, hp', ha'⟩
      change c.mk' (value a * readLetters w) * x ∈ T
      rwa [map_mul,mul_assoc]
  choose w hw using steps
  let f : ℕ → T := fun n => ⟨_,(hw n).2.2.1⟩
  have hi : Function.Injective f := by
    intro n m he
    have he' : c.mk' (readLetters (w n)) * x = c.mk' (readLetters (w m)) * x :=
      congrArg Subtype.val he
    have hew := hinj (hw n).2.1 (hw m).2.1 (mul_right_cancel he')
    exact (hw n).1.symm.trans ((congrArg List.length hew).trans (hw m).1)
  have := Finite.of_injective f hi
  exact not_finite ℕ

def ahead (c : Con Base) (s : Labels) (f : c.Quotient → ℕ) (x : c.Quotient) :=
  (s ×ˢ (Finset.univ : Finset Bool)).filter fun a => f x ≤ f (c.mk' (value a) * x)

theorem rankings {c : Con Base} {i : ℕ} {s : Labels} (h : Protected c i s)
    (T : Finset c.Quotient) :
    ∃ f : c.Quotient → ℕ, (∀ x, x ∉ T → f x = 0) ∧
      ∀ x ∈ T, 0 < f x ∧ (ahead c s f x).card ≤ width i + 2 := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ht : T.Nonempty
    · obtain ⟨v,hv,hl⟩ := lowVertex h T ht
      obtain ⟨f,hf,hb⟩ := ih (T.erase v) (Finset.erase_ssubset hv)
      let g (x : c.Quotient) := if x ∈ T then f x + 1 else 0
      refine ⟨g, fun x hx => if_neg hx, ?_⟩
      intro x hx
      have hg : 0 < g x := by simp [g,hx]
      refine ⟨hg, ?_⟩
      by_cases he : x = v
      · subst x
        refine le_trans (Finset.card_le_card ?_) hl
        intro a ha
        obtain ⟨ha,hh⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨ha, ?_⟩
        by_contra hh'
        have hu : g (c.mk' (value a) * v) = 0 := if_neg hh'
        omega
      · refine le_trans (Finset.card_le_card ?_) (hb x (Finset.mem_erase.mpr ⟨he,hx⟩)).2
        intro a ha
        obtain ⟨ha,hh⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨ha, ?_⟩
        unfold g at hh
        rw [if_pos hx] at hh
        split at hh <;> omega
    · exact ⟨fun _ => 0, fun _ _ => rfl, fun x hx => (ht ⟨x,hx⟩).elim⟩

def giveRow (c : Con Base) (f : c.Quotient → ℕ) (x a : Base) : Bool :=
  decide (f (c.mk' x)⁻¹ ≤ f (c.mk' (x * a))⁻¹)

theorem fromRank {c : Con Base} {s : Labels} {f : c.Quotient → ℕ} {x : Base}
    {D : ℕ} (h : (ahead c s f (c.mk' x)⁻¹).card ≤ D) :
    (s.filter fun a => giveRow c f x a = true).card ≤ D ∧
    (s.filter fun a => giveRow c f (x * a⁻¹) a = false).card ≤ D := by
  constructor
  · refine le_trans (Finset.card_le_card_of_injOn (fun a => (a,false)) ?_ ?_) h
    · intro a ha
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mk_mem_product ha (Finset.mem_univ _), ?_⟩
      simp only [giveRow,decide_eq_true_eq,map_mul,mul_inv_rev] at he
      change f (c.mk' x)⁻¹ ≤ f (c.mk' (a⁻¹) * (c.mk' x)⁻¹)
      rwa [map_inv]
    · intro a _ b _ he
      exact congrArg Prod.fst he
  · refine le_trans (Finset.card_le_card_of_injOn (fun a => (a,true)) ?_ ?_) h
    · intro a ha
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mk_mem_product ha (Finset.mem_univ _), ?_⟩
      unfold giveRow at he
      rw [inv_mul_cancel_right,decide_eq_false_iff_not, not_le,map_mul,map_inv,
        mul_inv_rev,inv_inv] at he
      exact he.le
    · intro a _ b _ he
      exact congrArg Prod.fst he

open Filter Topology

theorem protectedFits {c : Con Base} {i : ℕ} {s : Labels} (h : Protected c i s) :
    Fits c s (width i + 2) := by
  obtain ⟨q,hq⟩ := exists_surjective_nat Base
  let T (n : ℕ) := (Finset.range n).image (fun j => (c.mk' (q j))⁻¹)
  choose f hf using fun n => rankings h (T n)
  let r (n : ℕ) := giveRow c (f n)
  obtain ⟨v, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq r
  have hv' (x a : Base) : ∀ᶠ n in atTop, r (φ n) x a = v x a := by
    have hh := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hv x) a
    rw [nhds_discrete, tendsto_pure] at hh
    exact hh
  refine ⟨v, ?_, ?_⟩
  · intro x y hxy
    have hxy' : c.mk' x = c.mk' y := c.eq.mpr hxy
    funext a
    obtain ⟨n,hx,hy⟩ := ((hv' x a).and (hv' y a)).exists
    rw [← hx, ← hy]
    simp only [r,giveRow,map_mul,hxy']
  · intro x
    obtain ⟨k,rfl⟩ := hq x
    have ht : ∀ᶠ n in atTop, ∀ a ∈ s,
        r (φ n) (q k) a = v (q k) a ∧ r (φ n) (q k * a⁻¹) a = v (q k * a⁻¹) a :=
      (eventually_all_finset s).mpr fun a _ => (hv' (q k) a).and (hv' (q k * a⁻¹) a)
    obtain ⟨n,hn,hn'⟩ := (ht.and (eventually_ge_atTop (k+1))).exists
    have hm : n ≤ φ n := hφ.id_le n
    have hmem : (c.mk' (q k))⁻¹ ∈ T (φ n) :=
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
    have h₁ : (s.filter fun a => v (q k) a = true) =
        (s.filter fun a => r (φ n) (q k) a = true) :=
      Finset.filter_congr fun a ha => by rw [(hn a ha).1]
    have h₂ : (s.filter fun a => v (q k * a⁻¹) a = false) =
        (s.filter fun a => r (φ n) (q k * a⁻¹) a = false) :=
      Finset.filter_congr fun a ha => by rw [(hn a ha).2]
    rw [h₁, h₂]
    exact fromRank ((hf (φ n)).2 _ hmem).2

end

abbrev MarkWord := List (Bool × Bool)

def gap (u v : MarkWord) := FreeGroup.norm ((FreeGroup.mk u)⁻¹ * FreeGroup.mk v)

theorem gap_bound (u v : MarkWord) : gap u v ≤ u.length + v.length := by
  unfold gap
  apply (FreeGroup.norm_mul_le _ _).trans
  rw [FreeGroup.norm_inv_eq]
  exact Nat.add_le_add FreeGroup.norm_mk_le FreeGroup.norm_mk_le

theorem reduced_norm {w : MarkWord} (hw : FreeGroup.IsReduced w) :
    FreeGroup.norm (FreeGroup.mk w) = w.length := by
  rw [FreeGroup.norm, FreeGroup.toWord_mk, hw.reduce_eq]

theorem gap_left {v : MarkWord} (hv : FreeGroup.IsReduced v) :
    gap [] v = v.length := by
  change FreeGroup.norm ((1 : Base)⁻¹ * _) = _
  rw [inv_one,one_mul,reduced_norm hv]

theorem gap_right {v : MarkWord} (hv : FreeGroup.IsReduced v) :
    gap v [] = v.length := by
  change FreeGroup.norm ((FreeGroup.mk v)⁻¹ * 1) = _
  rw [mul_one,FreeGroup.norm_inv_eq,reduced_norm hv]

theorem gap_same (a : Bool × Bool) (u v : MarkWord) :
    gap (a::u) (a::v) = gap u v := by
  have he (w : MarkWord) : FreeGroup.mk (a::w) = FreeGroup.mk [a] * FreeGroup.mk w :=
    by rw [FreeGroup.mul_mk]; rfl
  unfold gap
  rw [he u,he v,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem gap_diff {a b : Bool × Bool} {u v : MarkWord} (ha : FreeGroup.IsReduced (a::u))
    (hb : FreeGroup.IsReduced (b::v)) (hne : a ≠ b) :
    gap (a::u) (b::v) = (a::u).length + (b::v).length := by
  have hrev : FreeGroup.IsReduced (FreeGroup.invRev (a::u)) := by
    rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_invRev, ha.reduce_eq]
  have hred : FreeGroup.IsReduced (FreeGroup.invRev (a::u) ++ b::v) := by
    refine List.isChain_append.mpr ⟨hrev,hb,?_⟩
    rw [FreeGroup.invRev_cons]
    change ∀ x ∈ (FreeGroup.invRev u ++ [(a.1,!a.2)]).getLast?,
      ∀ y ∈ (b::v).head?, x.1 = y.1 → x.2 = y.2
    rcases a with ⟨a,α⟩
    rcases b with ⟨b,β⟩
    cases α <;> cases β <;> simp_all
  rw [gap,FreeGroup.inv_mk,FreeGroup.mul_mk,reduced_norm hred,
    List.length_append, FreeGroup.invRev_length]

theorem three_words (u v w : MarkWord) (hu : FreeGroup.IsReduced u)
    (hv : FreeGroup.IsReduced v) (hw : FreeGroup.IsReduced w) :
    u.length + gap v w ≤ max (v.length + gap u w) (w.length + gap u v) := by
  induction u generalizing v w with
  | nil =>
    rw [gap_left hw, gap_left hv, List.length_nil, zero_add]
    exact (gap_bound v w).trans (le_max_left _ _)
  | cons a u ih =>
    have hle := gap_bound v w
    cases v with
    | nil => rw [gap_left hw, gap_right hu]; omega
    | cons b v =>
      by_cases hab : a = b
      · subst b
        cases w with
        | nil => rw [gap_right hv, gap_right hu]; omega
        | cons d w =>
          by_cases had : a = d
          · subst d
            have ih' := ih v w (List.IsChain.tail hu) (List.IsChain.tail hv)
              (List.IsChain.tail hw)
            simp only [gap_same, List.length_cons]
            omega
          · rw [gap_diff hu hw had]
            omega
      · rw [gap_diff hu hv hab]
        omega

theorem dist_bot (x y : Base) : wordDist ⊥ x y = FreeGroup.norm (x⁻¹ * y) := by
  have he : {n | ∃ z : Base, (⊥ : Con Base) (x*z) y ∧ z.toWord.length = n} =
      {FreeGroup.norm (x⁻¹ * y)} := by
    ext n
    change (∃ z : Base, x*z = y ∧ z.toWord.length = n) ↔ n = _
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [eq_inv_mul_iff_mul_eq.mpr hz]; rfl
    · intro hn
      exact ⟨x⁻¹ * y, mul_inv_cancel_left _ _, hn.symm⟩
  rw [wordDist,he,csInf_singleton]

theorem initial : Stage ⊥ ∅ := by
  refine ⟨⟨FreeGroup.of false,FreeGroup.of true,?_⟩, ?_, ⟨0,?_⟩, by simp⟩
  · intro h
    have hw := congrArg FreeGroup.toWord
      (show FreeGroup.of false * FreeGroup.of true = FreeGroup.of true * FreeGroup.of false from h)
    have hn : [(false,true),(true,true)] ≠ [(true,true),(false,true)] := by decide
    exact hn hw
  · intro x n hn hh
    change x = 1
    apply pow_left_injective hn.ne'
    change x ^ n = 1 ^ n
    rw [one_pow]
    exact hh
  · intro x y z w
    have hh := three_words (x⁻¹*y).toWord (x⁻¹*z).toWord (x⁻¹*w).toWord
      FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
    have he (a b : Base) : gap (x⁻¹*a).toWord (x⁻¹*b).toWord = FreeGroup.norm (a⁻¹*b) := by
      rw [gap,FreeGroup.mk_toWord,FreeGroup.mk_toWord,mul_inv_rev,
        mul_assoc,inv_mul_cancel_left]
    simp only [he] at hh
    simp only [dist_bot, add_zero]
    exact hh

noncomputable section
open Classical

def len (c : Con Base) (x : c.Quotient) : ℕ :=
  sInf {n | ∃ z : Base, c.mk' z = x ∧ FreeGroup.norm z = n}

def md (c : Con Base) (x y : c.Quotient) := len c (x⁻¹ * y)

def Four (c : Con Base) (δ : ℕ) : Prop :=
  ∀ x y z w, md c x y + md c z w ≤
    max (md c x z + md c y w) (md c x w + md c y z) + δ

theorem len_rep (c : Con Base) (x : c.Quotient) :
    ∃ z : Base, c.mk' z = x ∧ FreeGroup.norm z = len c x := by
  obtain ⟨z,hz⟩ := c.mk'_surjective x
  exact Nat.sInf_mem (s := {n | ∃ u : Base, c.mk' u = x ∧ FreeGroup.norm u = n})
    ⟨_,z,hz,rfl⟩

theorem len_mk_le (c : Con Base) (x : Base) : len c (c.mk' x) ≤ FreeGroup.norm x :=
  Nat.sInf_le (s := {n | ∃ z : Base, c.mk' z = c.mk' x ∧ FreeGroup.norm z = n})
    ⟨x,rfl,rfl⟩

theorem len_one (c : Con Base) : len c 1 = 0 := by
  have h := len_mk_le c 1
  rw [map_one,FreeGroup.norm_one] at h
  omega

theorem len_mul (c : Con Base) (x y : c.Quotient) :
    len c (x*y) ≤ len c x + len c y := by
  obtain ⟨u,rfl,hu⟩ := len_rep c x
  obtain ⟨v,rfl,hv⟩ := len_rep c y
  rw [← hu,← hv,← map_mul]
  exact (len_mk_le _ _).trans (FreeGroup.norm_mul_le _ _)

theorem len_inv (c : Con Base) (x : c.Quotient) : len c x⁻¹ = len c x := by
  have aux (y : c.Quotient) : len c y⁻¹ ≤ len c y := by
    obtain ⟨u,rfl,hu⟩ := len_rep c y
    rw [← hu, ← map_inv, ← FreeGroup.norm_inv_eq (x := u)]
    exact len_mk_le _ _
  exact le_antisymm (aux x) (by simpa only [inv_inv] using aux x⁻¹)

theorem md_symm (c : Con Base) (x y : c.Quotient) : md c x y = md c y x := by
  unfold md
  rw [← len_inv c (x⁻¹ * y), mul_inv_rev,inv_inv]

theorem md_mk (c : Con Base) (x y : Base) : md c (c.mk' x) (c.mk' y) = wordDist c x y := by
  unfold md len wordDist
  congr 1
  ext n
  change (∃ z : Base, c.mk' z = (c.mk' x)⁻¹ * c.mk' y ∧ FreeGroup.norm z = n) ↔ _
  simp only [eq_inv_mul_iff_mul_eq, ← map_mul, Set.mem_ofPred_eq]
  exact exists_congr fun z => and_congr (c.eq (a := x * z) (b := y)) Iff.rfl

theorem four_of_stage {c : Con Base} {p : Finset Requests} (h : Stage c p) :
    ∃ δ, Four c δ := by
  obtain ⟨δ,hδ⟩ := h.2.2.1
  refine ⟨δ, ?_⟩
  intro x y z w
  obtain ⟨x,rfl⟩ := c.mk'_surjective x
  obtain ⟨y,rfl⟩ := c.mk'_surjective y
  obtain ⟨z,rfl⟩ := c.mk'_surjective z
  obtain ⟨w,rfl⟩ := c.mk'_surjective w
  simp only [md_mk]
  exact hδ x y z w

def sphereBall (c : Con Base) (r : ℕ) : Finset c.Quotient :=
  ((List.finite_length_le (Bool × Bool) r).image (fun w => c.mk' (FreeGroup.mk w))).toFinset

theorem mem_ball {c : Con Base} {r : ℕ} {x : c.Quotient} :
    x ∈ sphereBall c r ↔ len c x ≤ r := by
  rw [sphereBall,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (len_mk_le c _).trans (FreeGroup.norm_mk_le.trans hw)
  · intro hx
    obtain ⟨u,hu,hn⟩ := len_rep c x
    exact ⟨u.toWord, hn.le.trans hx, by simpa only [FreeGroup.mk_toWord] using hu⟩

def Expands (c : Con Base) : Prop :=
  ∃ K, ∀ r : ℕ, 2 * (sphereBall c r).card ≤ (sphereBall c (r+K)).card

theorem expand_of_fits {c : Con Base} {s : Labels} {D : ℕ} (hf : Fits c s D)
    (hd : 0 < D) (hs : 3*D ≤ s.card) : Expands c := by
  obtain ⟨r,hr,hl⟩ := hf
  let l := Function.surjInv c.mk'_surjective
  have hL (x) : c.mk' (l x) = x := Function.rightInverse_surjInv _ x
  let K := ∑ a ∈ s, FreeGroup.norm a
  refine ⟨K, ?_⟩
  intro n
  let T := sphereBall c n
  let U := sphereBall c (n+K)
  let R (x : c.Quotient) (a : Base) : ℕ := if r (l x) a = false then 1 else 0
  let C (x : c.Quotient) (a : Base) : ℕ := if r (l x * a⁻¹) a = false then 1 else 0
  have hrow (x : c.Quotient) : 2*D ≤ ∑ a ∈ s, R x a := by
    have h := (hl (l x)).1
    have hp := s.card_filter_add_card_filter_not (fun a => r (l x) a = true)
    unfold R
    rw [Finset.sum_boole, Nat.cast_id]
    simp only [Bool.not_eq_true] at hp
    omega
  have hcol (x : c.Quotient) : ∑ a ∈ s, C x a ≤ D := by
    unfold C
    rw [Finset.sum_boole, Nat.cast_id]
    exact (hl (l x)).2
  have hsum (a : Base) (ha : a ∈ s) : ∑ x ∈ T, R x a ≤ ∑ y ∈ U, C y a := by
    let g (x : c.Quotient) := x * c.mk' a
    have hg : Set.InjOn g T := fun _ _ _ _ h => mul_right_cancel h
    have hsub : T.image g ⊆ U := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact mem_ball.mpr ((len_mul _ _ _).trans (Nat.add_le_add (mem_ball.mp hx)
        ((len_mk_le c _).trans (Finset.single_le_sum (f := FreeGroup.norm)
          (fun _ _ => Nat.zero_le _) ha))))
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => C y a)
      hsub (fun _ _ _ => Nat.zero_le _))
    rw [Finset.sum_image hg]
    apply Finset.sum_le_sum
    intro x hx
    have he : c (l (g x) * a⁻¹) (l x) := by
      apply c.eq.mp
      change c.mk' (l (g x) * a⁻¹) = c.mk' (l x)
      rw [map_mul,map_inv,hL,hL]
      exact mul_inv_cancel_right _ _
    unfold C R
    rw [hr _ _ he]
  have hh : (T.card * 2) * D ≤ U.card * D := by
    calc
      _ = ∑ _ ∈ T, 2*D := by simp [mul_assoc]
      _ ≤ ∑ x ∈ T, ∑ a ∈ s, R x a := Finset.sum_le_sum fun x _ => hrow x
      _ = ∑ a ∈ s, ∑ x ∈ T, R x a := Finset.sum_comm
      _ ≤ ∑ a ∈ s, ∑ x ∈ U, C x a := Finset.sum_le_sum hsum
      _ = ∑ x ∈ U, ∑ a ∈ s, C x a := Finset.sum_comm
      _ ≤ ∑ _ ∈ U, D := Finset.sum_le_sum fun x _ => hcol x
      _ = _ := by simp
  rw [Nat.mul_comm 2]
  exact Nat.le_of_mul_le_mul_right hh hd

end
noncomputable section
open Classical

theorem grow_start : Expands ⊥ := by
  let s : Labels := {FreeGroup.of true, FreeGroup.of false, (FreeGroup.of true)⁻¹}
  have hsize : 3 * 1 ≤ s.card := by unfold s; decide +kernel
  have hgap : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      FreeGroup.norm (a⁻¹*b) = 2 ∧ FreeGroup.norm (a*b⁻¹) = 2 := by unfold s; decide +kernel
  have h1 : ∀ a ∈ s, FreeGroup.norm a = 1 := by unfold s; decide +kernel
  have ht (x a b : Base) (hna : FreeGroup.norm a = 1) (hnb : FreeGroup.norm b = 1) (hab : FreeGroup.norm (a⁻¹*b) = 2)
      (ha : FreeGroup.norm (x*a) ≤ FreeGroup.norm x)
      (hb : FreeGroup.norm (x*b) ≤ FreeGroup.norm x) : False := by
    have hh := three_words (x⁻¹).toWord a.toWord b.toWord FreeGroup.isReduced_toWord
      FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
    simp only [gap,FreeGroup.mk_toWord,inv_inv] at hh
    change FreeGroup.norm (x⁻¹) + FreeGroup.norm (a⁻¹*b) ≤
      max (FreeGroup.norm a + FreeGroup.norm (x*b)) (FreeGroup.norm b + FreeGroup.norm (x*a)) at hh
    rw [FreeGroup.norm_inv_eq] at hh
    omega
  apply expand_of_fits _ (by decide : 0 < 1) hsize
  let r (x a : Base) := decide (FreeGroup.norm (x*a) ≤ FreeGroup.norm x)
  refine ⟨r,fun x y hxy => congrArg r (show x = y from hxy), ?_⟩
  intro x
  constructor
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
    by_contra hn
    exact ht x a b (h1 a ha) (h1 b hb) (hgap a ha b hb hn).1 (of_decide_eq_true ha') (of_decide_eq_true hb')
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
    by_contra hn
    simp only [r,decide_eq_false_iff_not,not_le,inv_mul_cancel_right] at ha' hb'
    exact ht x a⁻¹ b⁻¹ (by rw [FreeGroup.norm_inv_eq,h1 a ha])
      (by rw [FreeGroup.norm_inv_eq,h1 b hb]) (by rw [inv_inv]; exact (hgap a ha b hb hn).2) ha'.le hb'.le

end
noncomputable section
open Classical
variable {c : Con Base} {δ r : ℕ}

theorem large_ball (hg : Expands c) (δ m : ℕ) :
    ∃ r : ℕ, δ < r ∧ (2*m+1) * (sphereBall c (19*r)).card <
      (sphereBall c (20*r)).card := by
  obtain ⟨K,hK⟩ := hg
  let k := 2*m+2
  let r := δ + k*K + 1
  have aux (j : ℕ) : 2^j * (sphereBall c (19*r)).card ≤
      (sphereBall c (19*r+j*K)).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,Nat.succ_mul j K,← Nat.add_assoc]
      exact (Nat.mul_le_mul_left 2 ih).trans (hK _)
  have hexp (j : ℕ) : j < 2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have hpos : 0 < (sphereBall c (19*r)).card :=
    Finset.card_pos.mpr ⟨1,mem_ball.mpr (by rw [len_one]; omega)⟩
  refine ⟨r,by unfold r; omega, ?_⟩
  have hm : 2*m+1 < 2^k := lt_trans (show 2*m+1 < k by unfold k; omega) (hexp k)
  refine (Nat.mul_lt_mul_of_pos_right hm hpos).trans_le ((aux k).trans
    (Finset.card_le_card ?_))
  intro x hx
  exact mem_ball.mpr ((mem_ball.mp hx).trans (by unfold r; omega))

theorem cut_point (c : Con Base) (x : c.Quotient) (j : ℕ) :
    ∃ p : c.Quotient, len c p ≤ j ∧ md c p x ≤ len c x - j := by
  obtain ⟨z,rfl,hz⟩ := len_rep c x
  let u := FreeGroup.mk (z.toWord.take j)
  let v := FreeGroup.mk (z.toWord.drop j)
  have he : u * v = z := by
    unfold u v
    rw [FreeGroup.mul_mk,List.take_append_drop,FreeGroup.mk_toWord]
  refine ⟨c.mk' u, (len_mk_le _ _).trans (FreeGroup.norm_mk_le.trans ?_), ?_⟩
  · simp
  · rw [← hz,md,← he,map_mul,inv_mul_cancel_left,he]
    exact (len_mk_le _ _).trans (FreeGroup.norm_mk_le.trans (by simp [FreeGroup.norm]))

theorem md_one (c : Con Base) (x : c.Quotient) : md c 1 x = len c x := by
  simp [md]

theorem cap_cover (h : Four c δ) (hr : δ < r)
    (x : c.Quotient) (hx : 19*r ≤ len c x) :
    ∃ p : c.Quotient, ∀ y : c.Quotient, len c y ≤ 20*r → md c x y ≤ 34*r →
      p⁻¹ * y ∈ sphereBall c (19*r) := by
  obtain ⟨p,hp,hpx⟩ := cut_point c x (3*r)
  refine ⟨p, ?_⟩
  intro y hy he
  have hh := h 1 x p y
  rw [md_one,md_one,md_one,md_symm c x p] at hh
  rw [mem_ball]
  change md c p y ≤ _
  omega

theorem avoid_two (h : Four c δ) (hr : δ < r)
    (x : c.Quotient) (hx : 19*r ≤ len c x) :
    ∃ U : Finset c.Quotient, U.card ≤ 2 * (sphereBall c (19*r)).card ∧
      ∀ y : c.Quotient, len c y ≤ 20*r → y ∉ U →
        34*r < md c x y ∧ 34*r < md c x⁻¹ y⁻¹ := by
  obtain ⟨p,hp⟩ := cap_cover h hr x hx
  obtain ⟨q,hq⟩ := cap_cover h hr x⁻¹ (by rwa [len_inv])
  let B := sphereBall c (19*r)
  refine ⟨B.image (fun z => p*z) ∪ B.image (fun z => (q*z)⁻¹), ?_, ?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  · intro y hy hn
    constructor
    · by_contra! hh
      exact hn (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
        ⟨_,hp _ hy hh,mul_inv_cancel_left _ _⟩)))
    · by_contra! hh
      exact hn (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
        ⟨_,hq _ (by rwa [len_inv]) hh,by simp⟩)))

theorem choose_points (h : Four c δ) (hr : δ < r) (m : ℕ)
    (hm : (2*m+1) * (sphereBall c (19*r)).card < (sphereBall c (20*r)).card) :
    ∃ T : Finset c.Quotient, T.card = m ∧ (∀ x ∈ T, 19*r ≤ len c x ∧ len c x ≤ 20*r) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 34*r < md c x y ∧ 34*r < md c x⁻¹ y⁻¹ := by
  induction m with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    obtain ⟨T,hT,ht,he⟩ := ih ((Nat.mul_le_mul_right _ (by omega)).trans_lt hm)
    choose! U hU hu using fun x (hx : x ∈ T) => avoid_two h hr x (ht x hx).1
    let B := sphereBall c (19*r)
    have hs : (B ∪ T.biUnion U).card < (sphereBall c (20*r)).card := by
      refine lt_of_le_of_lt ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum hU)) _)) ?_
      rw [Finset.sum_const, hT,smul_eq_mul]
      unfold B
      nlinarith
    obtain ⟨y,hy,hny⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
    have hy' := mem_ball.mp hy
    have hylo : 19*r ≤ len c y := by
      by_contra! hl
      exact hny (Finset.mem_union.mpr (.inl (mem_ball.mpr hl.le)))
    have hg (x) (hx : x ∈ T) := hu x hx y hy' (fun hh => hny (Finset.mem_union.mpr
      (.inr (Finset.mem_biUnion.mpr ⟨x,hx,hh⟩))))
    have hn : y ∉ T := by
      intro hx
      have hh := (hg y hx).1
      simp [md,len_one] at hh
    refine ⟨insert y T,by rw [Finset.card_insert_of_notMem hn,hT],?_,?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨hylo,hy'⟩
      · exact ht _ hz
    · intro u hu' v hv hne
      rcases Finset.mem_insert.mp hu' with heq|hu1
      · subst u
        rw [md_symm c y v,md_symm c y⁻¹ v⁻¹]
        exact hg _ (Finset.mem_of_mem_insert_of_ne hv (Ne.symm hne))
      · rcases Finset.mem_insert.mp hv with heq|hv1
        · subst v
          exact hg u hu1
        · exact he u hu1 v hv1 hne

end
noncomputable section
open Classical

variable {c : Con Base} {δ r : ℕ}

theorem push_apart (h : Four c δ) (hr : δ < r)
    (u v x : c.Quotient) (hu : len c u ≤ 20*r) (hv : 34*r ≤ len c v)
    (he : md c u v ≤ 20*r) (hx : len c x ≤ 40*r)
    (hd : 34*r ≤ md c u x) : md c u x + 13*r ≤ md c v x := by
  have hh := h 1 v u x
  rw [md_one,md_one,md_one,md_symm c v u] at hh
  omega

theorem packed (hg : Expands c) (h : Four c δ) (m : ℕ) :
    ∃ (r : ℕ) (y : Fin m × Bool → c.Quotient), δ < r ∧
      (∀ j, (y (j,true))⁻¹ = y (j,false)) ∧
      (∀ a, 34*r ≤ len c (y a) ∧ len c (y a) ≤ 40*r) ∧
      ∀ a b, a ≠ b → 60*r ≤ md c (y a) (y b) := by
  obtain ⟨r,hr,hcard⟩ := large_ball hg δ (2*m)
  obtain ⟨T,hT,ht,he⟩ := choose_points h hr _ hcard
  let e : Fin m × Bool ≃ T := Fintype.equivOfCardEq (by simp [hT,Nat.mul_comm])
  let x (a : Fin m × Bool) := (e a).val
  let rev (a : Fin m × Bool) := (a.1,!a.2)
  let y (a) := x a * (x (rev a))⁻¹
  have hlen (a) := (ht (x a) (e a).property).2
  have hne (a b) (hn : a ≠ b) := he (x a) (e a).property (x b) (e b).property
    (fun hxy => hn (e.injective (Subtype.ext hxy)))
  have hy (a) : 34*r ≤ len c (y a) ∧ len c (y a) ≤ 40*r := by
    constructor
    · have hn : a ≠ rev a := by rcases a with ⟨a,b⟩; cases b <;> simp [rev]
      have hh := (hne a _ hn).2
      rw [md,inv_inv] at hh
      exact hh.le
    · have hh := len_mul c (x a) (x (rev a))⁻¹
      rw [len_inv] at hh
      unfold y
      have haa := hlen a
      have := hlen (rev a)
      omega
  have hclose (a) : md c (x a) (y a) ≤ 20*r := by
    unfold md y
    rw [inv_mul_cancel_left, len_inv]
    exact hlen _
  refine ⟨r,y,hr,?_,hy,?_⟩
  · intro j
    simp [y,rev,mul_inv_rev]
  intro a b hn
  have h1 := push_apart h hr _ _ _ (hlen a) (hy a).1 (hclose a)
    ((hlen b).trans (by omega)) (hne a b hn).1.le
  have h2 := (hne a b hn).1
  rw [md_symm c (y a) (x b)] at h1
  have h3 := push_apart h hr _ _ _ (hlen b) (hy b).1 (hclose b)
    (hy a).2 (by omega)
  rw [md_symm c (y a) (y b)]
  omega

end
noncomputable section
open Classical
variable {c : Con Base} {δ r : ℕ} {s : Labels}

def Spaced (c : Con Base) (s : Labels) (r : ℕ) : Prop :=
  (∀ a : Letter, a.1 ∈ s →
    34*r ≤ len c (c.mk' (value a)) ∧ len c (c.mk' (value a)) ≤ 40*r) ∧
  ∀ a b : Letter, a.1 ∈ s → b.1 ∈ s → a ≠ b →
    60*r ≤ md c (c.mk' (value a)) (c.mk' (value b))

theorem fresh (hg : Expands c) (h : Four c δ) (m : ℕ) :
    ∃ (s : Labels) (r : ℕ), s.card = m ∧ Separate c s ∧ δ < r ∧ Spaced c s r := by
  obtain ⟨r,y,hr,hy,hl,hd⟩ := packed hg h m
  let f (j : Fin m) := Function.surjInv c.mk'_surjective (y (j,true))
  have hf (j : Fin m) : c.mk' (f j) = y (j,true) := Function.rightInverse_surjInv _ _
  have hj : Function.Injective (fun j => y (j,true)) := by
    intro a b he
    by_contra hn
    have hh := hd (a,true) (b,true) (by simp [hn])
    change y (a,true) = y (b,true) at he
    rw [he,md,inv_mul_cancel,len_one] at hh
    omega
  have hfi : Function.Injective f := by
    intro a b he
    apply hj
    change y (a,true) = y (b,true)
    rw [← hf,← hf,he]
  let t := Finset.univ.image f
  have rep (a : Letter) (ha : a.1 ∈ t) :
      ∃ b : Fin m × Bool, a = (f b.1,b.2) ∧ c.mk' (value a) = y b := by
    rcases a with ⟨a,b⟩
    change a ∈ Finset.univ.image f at ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    refine ⟨(j,b), rfl, ?_⟩
    cases b
    · change c.mk' (f j)⁻¹ = y (j,false)
      rw [map_inv,hf,hy]
    · exact hf j
  refine ⟨t,r,by simp [t, Finset.card_image_of_injective _ hfi],?_,hr,?_,?_⟩
  · intro a ha b hb he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
    rw [hf,hf] at he
    exact congrArg f (hj he)
  · intro a ha
    obtain ⟨b,_,he⟩ := rep a ha
    rw [he]
    exact hl b
  · intro a b ha hb hn
    obtain ⟨u,hu,he⟩ := rep a ha
    obtain ⟨v,hv,hf'⟩ := rep b hb
    rw [he,hf']
    apply hd
    rintro rfl
    exact hn (hu.trans hv.symm)

def ev (c : Con Base) (w : Word) := c.mk' (readLetters w)

theorem ev_cons (c : Con Base) (a : Letter) (w : Word) :
    ev c (a::w) = c.mk' (value a) * ev c w := map_mul _ _ _

theorem ev_nil (c : Con Base) : ev c [] = 1 := map_one _

theorem good_tail {a : Letter} {w : Word} (h : Good s ∅ (a::w)) : Good s ∅ w :=
  ⟨fun b hb => h.1 _ (List.mem_cons_of_mem _ hb),List.IsChain.tail h.2.1,by simp⟩

theorem increment (h : Four c δ) (hr : δ < r) (hs : Spaced c s r)
    (w : Word) (a : Letter) (hg : Good s ∅ (a::w)) :
    len c (ev c w) + 18*r ≤ len c (ev c (a::w)) := by
  induction w generalizing a with
  | nil =>
    rw [ev_cons,ev_nil,mul_one,len_one]
    have := (hs.1 a (hg.1 a (by simp))).1
    omega
  | cons b w ih =>
    have hw := good_tail hg
    have ha := hg.1 a (by simp)
    have hb := hw.1 b (by simp)
    have hne : (a.1,!a.2) ≠ b := by
      rintro rfl
      have hh := (FreeGroup.isReduced_cons_cons.mp hg.2.1).1 rfl
      have hh' : a.2 = !a.2 := hh
      cases heq : a.2 <;> simp [heq] at hh'
    have he := hs.2 (a.1,!a.2) b ha hb hne
    have hinv : value (a.1,!a.2) = (value a)⁻¹ := by
      rcases a with ⟨a,b⟩
      cases b <;> simp [value]
    rw [hinv,map_inv] at he
    have ht := h 1 (ev c (b::w)) (c.mk' (value a))⁻¹ (c.mk' (value b))
    have h₁ : md c (ev c (b::w)) (c.mk' (value b)) = len c (ev c w) := by
      rw [md_symm,md,ev_cons,inv_mul_cancel_left]
    have h₂ : md c (ev c (b::w)) (c.mk' (value a))⁻¹ =
        len c (ev c (a::b::w)) := by
      rw [md_symm,md,inv_inv,ev_cons c a]
    rw [md_one,md_one,md_one,len_inv,h₁,h₂] at ht
    have h₃ := (hs.1 a ha).2
    have h₄ := (hs.1 b hb).2
    have h₅ := ih b hw
    omega

theorem long_reading (h : Four c δ) (hr : δ < r) (hs : Spaced c s r)
    (w : Word) (hg : Good s ∅ w) : w.length ≤ len c (ev c w) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ihh := ih (good_tail hg)
    have := increment h hr hs w a hg
    rw [List.length_cons]
    omega

theorem readings_inj (h : Four c δ) (hr : δ < r) (hs : Spaced c s r) :
    Set.InjOn (ev c) {w | Good s ∅ w} := by
  intro w hw v hv he
  change Good s ∅ w at hw
  change Good s ∅ v at hv
  induction w generalizing v with
  | nil =>
    have hh := long_reading h hr hs v hv
    rw [← he,ev_nil,len_one] at hh
    exact (List.length_eq_zero_iff.mp (by omega)).symm
  | cons a w ih =>
    cases v with
    | nil =>
      have hh := long_reading h hr hs (a::w) hw
      rw [he,ev_nil,len_one,List.length_cons] at hh
      omega
    | cons b v =>
      by_cases hab : a = b
      · subst b
        rw [ev_cons,ev_cons] at he
        exact congrArg (List.cons a) (ih (mul_left_cancel he) (good_tail hw) (good_tail hv))
      have ha := hw.1 a (by simp)
      have hb := hv.1 b (by simp)
      have h₁ := hs.2 a b ha hb hab
      have h₂ := (hs.1 a ha).2
      have h₃ := (hs.1 b hb).2
      have h₄ := increment h hr hs w a hw
      have h₅ := increment h hr hs v b hv
      rw [← he] at h₅
      have hh := h 1 (ev c (a::w)) (c.mk' (value a)) (c.mk' (value b))
      have hut : md c (ev c (a::w)) (c.mk' (value a)) = len c (ev c w) := by
        rw [md_symm,md,ev_cons,inv_mul_cancel_left]
      have hvt : md c (ev c (a::w)) (c.mk' (value b)) = len c (ev c v) := by
        rw [he,md_symm,md,ev_cons,inv_mul_cancel_left]
      rw [md_one,md_one,md_one,hut,hvt] at hh
      omega

end

theorem expand_protected {c : Con Base} {i : ℕ} {s : Labels} (h : Protected c i s) :
    Expands c := by
  refine expand_of_fits (protectedFits h) (by omega) ?_
  rw [h.1]
  have h2 := width_ge i
  have hle : 2^(2*i+4+3) ≤ sizeAt i :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  rw [pow_add _ (2*i+4) 3] at hle
  unfold width at h2 ⊢
  omega

theorem introduce {c : Con Base} {p : Finset Requests} (hp : Stage c p)
    (seed : c = ⊥ ∨ p.Nonempty) (i : ℕ) :
    ∃ s, Stage c (insert (i,s) p) := by
  have hg : Expands c := by
    rcases seed with rfl|⟨a,ha⟩
    · exact grow_start
    · exact expand_protected (hp.2.2.2 a ha)
  obtain ⟨δ,hh⟩ := four_of_stage hp
  obtain ⟨s,r,hs,hsep,hr,hsp⟩ := fresh hg hh (sizeAt i)
  refine ⟨s, hp.1, hp.2.1, hp.2.2.1, ?_⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|ha
  · refine ⟨hs,hsep,∅, by simp, readings_inj hh hr hsp, 1, ?_⟩
    intro w hw x hx
    have hl := long_reading hh hr hsp w hw
    have he : c.mk' x = ev c w := c.eq.mpr hx
    rw [← he] at hl
    rw [one_mul]
    exact (hl.trans (len_mk_le c x)).trans (Nat.le_succ _)
  · exact hp.2.2.2 a ha

def direction (a : Base) (b : Bool) : Base := if b then a else a⁻¹

noncomputable def routes (c : Con Base) (s : Labels) (y : c.Quotient) :
    List Bool → c.Quotient → ℕ := by
  classical
  exact fun bs => bs.rec (fun x => if x = y then 1 else 0)
    (fun b _ f x => ∑ a ∈ s, f (x * c.mk' (direction a b)))

def Thin (c : Con Base) (s : Labels) : Prop :=
  ∀ (y : c.Quotient) (bs : List Bool) (x : c.Quotient),
    (routes c s y bs x)^4 ≤ (s.card^3)^bs.length

def Pattern (c : Con Base) (s : Labels) (D : ℕ) : Prop :=
  ∃ (n : ℕ) (v : Fin n → Base) (E : Finset (Fin n × Base)) (target : Fin n × Base → Fin n),
    2 * D * n < E.card ∧ (∀ p ∈ E, p.2 ∈ s ∧ c (v p.1 * p.2) (v (target p))) ∧
      Set.InjOn (fun p => (target p,p.2)) E

noncomputable section
open Classical

def DirectedLoad {G : Type} [Group G] (s : Labels) (t : Base → G) (D : ℕ) :=
  ∃ r : G → Base → Bool, ∀ x : G,
    (s.filter fun a => r x a = true).card ≤ D ∧
    (s.filter fun a => r (x * (t a)⁻¹) a = false).card ≤ D

theorem dir_load {c : Con Base} {s : Labels} {D : ℕ} (h : Fits c s D)
    (b : Bool) : DirectedLoad s (fun a => c.mk' (direction a b)) D := by
  obtain ⟨r,hr,hl⟩ := h
  let l := Function.surjInv c.mk'_surjective
  have hL (x) : c.mk' (l x) = x := Function.rightInverse_surjInv _ x
  let R (x : c.Quotient) (a : Base) := r (l x) a
  have hR (x : c.Quotient) :
      (s.filter fun a => R x a = true).card ≤ D ∧
      (s.filter fun a => R (x * (c.mk' a)⁻¹) a = false).card ≤ D := by
    refine ⟨(hl (l x)).1, le_trans (Finset.card_le_card ?_) (hl (l x)).2⟩
    intro a ha
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    have hxy : c (l x * a⁻¹) (l (x * (c.mk' a)⁻¹)) := by
      apply c.eq.mp
      change c.mk' (l x * a⁻¹) = c.mk' (l (x * (c.mk' a)⁻¹))
      rw [map_mul,map_inv,hL,hL]
    rw [hr _ _ hxy]
    exact he
  cases b
  · refine ⟨fun x a => !R (x * (c.mk' a)⁻¹) a, fun x => ?_⟩
    constructor
    · simpa only [Bool.not_eq_true'] using (hR x).2
    · refine le_trans (Finset.card_le_card ?_) (hR x).1
      intro a ha
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
      change (!R (x * (c.mk' (a⁻¹))⁻¹ * (c.mk' a)⁻¹) a) = false at he
      rw [map_inv,inv_inv,mul_inv_cancel_right] at he
      exact Finset.mem_filter.mpr ⟨ha,by simpa using he⟩
  · exact ⟨R,hR⟩

theorem distribute {G : Type} [Group G] (T : Finset G) (s : Labels) (t : Base → G)
    (f : G → ℕ) (r : G → Base → Prop) [∀ x, DecidablePred (r x)] (D N : ℕ)
    (h : ∀ y, (s.filter fun a => r (y * (t a)⁻¹) a).card ≤ D)
    (hn : ∀ U : Finset G, ∑ y ∈ U, (f y)^2 ≤ N) :
    (∑ x ∈ T, ∑ a ∈ s.filter (r x), (f (x*t a))^2) ≤ D * N := by
  let U := T.biUnion fun x => s.image fun a => x * t a
  let F (x : G) (a : Base) := if r x a then (f (x*t a))^2 else 0
  let H (y : G) (a : Base) := if r (y * (t a)⁻¹) a then (f y)^2 else 0
  have hrow (a) (ha : a ∈ s) : ∑ x ∈ T, F x a ≤ ∑ y ∈ U, H y a := by
    let g (x : G) := x * t a
    have hg : Set.InjOn g T := fun _ _ _ _ h => mul_right_cancel h
    have hsub : T.image g ⊆ U := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => H y a)
      hsub (fun _ _ _ => Nat.zero_le _))
    rw [Finset.sum_image hg]
    exact Finset.sum_le_sum fun x _ => by simp only [F,H,g,mul_inv_cancel_right,le_refl]
  have hcol (y : G) : ∑ a ∈ s, H y a ≤ D * (f y)^2 := by
    unfold H
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h y)
  calc
    _ = ∑ x ∈ T, ∑ a ∈ s, F x a := by simp only [F,Finset.sum_filter]
    _ = ∑ a ∈ s, ∑ x ∈ T, F x a := Finset.sum_comm
    _ ≤ ∑ a ∈ s, ∑ y ∈ U, H y a := Finset.sum_le_sum hrow
    _ = ∑ y ∈ U, ∑ a ∈ s, H y a := Finset.sum_comm
    _ ≤ ∑ y ∈ U, D * (f y)^2 := Finset.sum_le_sum fun y _ => hcol y
    _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (hn U)

theorem load_bound {G : Type} [Group G] (T : Finset G) (s : Labels) (t : Base → G)
    (f : G → ℕ) (r : G → Base → Prop) [∀ x, DecidablePred (r x)] (D E N : ℕ)
    (hd : ∀ x, (s.filter (r x)).card ≤ D)
    (he : ∀ y, (s.filter fun a => r (y * (t a)⁻¹) a).card ≤ E)
    (hn : ∀ U : Finset G, ∑ y ∈ U, (f y)^2 ≤ N) :
    ∑ x ∈ T, (∑ a ∈ s.filter (r x), f (x*t a))^2 ≤ D * (E*N) := by
  calc
    _ ≤ ∑ x ∈ T, D * ∑ a ∈ s.filter (r x), (f (x*t a))^2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact le_trans sq_sum_le_card_mul_sum_sq (Nat.mul_le_mul_right _ (by simpa using hd x))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (distribute T s t f r E N he hn)

theorem both_loads {G : Type} [Group G] (T : Finset G) (s : Labels) (t : Base → G)
    (f : G → ℕ) (D N : ℕ) (h : DirectedLoad s t D)
    (hn : ∀ U : Finset G, ∑ y ∈ U, (f y)^2 ≤ N) :
    (∑ x ∈ T, (∑ a ∈ s, f (x*t a))^2) ≤ 4 * D * s.card * N := by
  obtain ⟨r,hr⟩ := h
  let P (x : G) (a : Base) := r x a = true
  let g (x : G) := ∑ a ∈ s.filter (P x), f (x*t a)
  let k (x : G) := ∑ a ∈ s.filter (fun a => ¬ P x a), f (x*t a)
  have h₁ : (∑ x ∈ T, (g x)^2) ≤ D * (s.card * N) :=
    load_bound T s t f P _ _ _ (fun x => (hr x).1) (fun _ => Finset.card_filter_le _ _) hn
  have h₂ : (∑ x ∈ T, (k x)^2) ≤ s.card * (D * N) :=
    load_bound T s t f (fun x a => ¬ P x a) _ _ _ (fun _ => Finset.card_filter_le _ _)
      (fun y => by simpa only [P,Bool.not_eq_true] using (hr y).2) hn
  calc
    _ ≤ ∑ x ∈ T, 2*((g x)^2+(k x)^2) := by
      apply Finset.sum_le_sum
      intro x hx
      have he : g x + k x = ∑ a ∈ s, f (x*t a) :=
        Finset.sum_filter_add_sum_filter_not _ _ _
      rw [← he]
      nlinarith [sq_nonneg ((g x : ℤ) - k x)]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      nlinarith

theorem routes_bound {c : Con Base} {s : Labels} {D : ℕ} (hf : Fits c s D)
    (y : c.Quotient) (bs : List Bool) (T : Finset c.Quotient) :
    ∑ x ∈ T, (routes c s y bs x)^2 ≤ (4*D*s.card)^bs.length := by
  induction bs generalizing T with
  | nil =>
    change (∑ x ∈ T, (if x = y then 1 else 0 : ℕ)^2) ≤ _^0
    simp [ite_pow]
    split <;> simp
  | cons b bs ih =>
    rw [List.length_cons,pow_succ']
    exact both_loads T s (fun a => c.mk' (direction a b)) (routes c s y bs)
      D _ (dir_load hf b) ih

theorem thin_of_fits {c : Con Base} {s : Labels} {D : ℕ}
    (hf : Fits c s D) (hm : (4*D)^2 ≤ s.card) : Thin c s := by
  intro y bs x
  have hu : (routes c s y bs x)^2 ≤ (4*D*s.card)^bs.length := by
    simpa using routes_bound hf y bs {x}
  calc
    _ = ((routes c s y bs x)^2)^2 := by ring
    _ ≤ ((4*D*s.card)^bs.length)^2 := by gcongr
    _ = ((4*D*s.card)^2)^bs.length := by rw [← pow_mul, Nat.mul_comm bs.length 2, pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_left
      rw [mul_pow]
      exact (Nat.mul_le_mul_right _ hm).trans (by rw [← pow_succ'])

end

theorem pattern_count {n : ℕ} {D : ℕ} {E : Finset (Fin n × Base)}
    (v : Fin n × Base → Fin n) (B : Fin n → Labels)
    (hb : ∀ i, (B i).card ≤ D)
    (hv : ∀ p ∈ E, p.2 ∈ B (v p))
    (hi : Set.InjOn (fun p => (v p,p.2)) E) : E.card ≤ n * D := by
  let Y : Finset (Σ _ : Fin n, Base) := Finset.univ.sigma B
  have hY : Y.card ≤ n * D := by
    unfold Y
    rw [Finset.card_sigma]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  refine le_trans (Finset.card_le_card_of_injOn
    (fun p => (⟨v p,p.2⟩ : Σ _ : Fin n, Base)) ?_ ?_) hY
  · exact fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hv p hp⟩
  · intro p hp q hq he
    exact hi hp hq (congrArg (fun z : Σ _ : Fin n, Base => (z.1,z.2)) he)

theorem pattern_obstructs {c : Con Base} {s : Labels} {D : ℕ}
    (hp : Pattern c s D) : ¬ Fits c s D := by
  obtain ⟨n,v,E,t,hsize,he,hi⟩ := hp
  rintro ⟨r,hr,hl⟩
  let P (p : Fin n × Base) := r (v p.1) p.2 = true
  have hrow : (E.filter P).card ≤ n * D := by
    refine pattern_count Prod.fst (fun i => s.filter fun a => r (v i) a = true)
      (fun i => (hl (v i)).1) ?_ ?_
    · intro p h
      obtain ⟨h,hp⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(he p h).1,hp⟩
    · exact fun _ _ _ _ h => h
  have hcol : (E.filter fun p => ¬P p).card ≤ n * D := by
    refine pattern_count t (fun i => s.filter fun a => r (v i * a⁻¹) a = false)
      (fun i => (hl (v i)).2) ?_ ?_
    · intro p h
      obtain ⟨h,hp⟩ := Finset.mem_filter.mp h
      refine Finset.mem_filter.mpr ⟨(he p h).1,?_⟩
      have hh := c.mul (he p h).2 (c.refl p.2⁻¹)
      rw [mul_inv_cancel_right] at hh
      rw [← hr _ _ hh]
      exact Bool.not_eq_true _ |>.mp hp
    · intro p h q hq h'
      exact hi (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp hq).1 h'
  have hh := E.card_filter_add_card_filter_not P
  nlinarith

def Marked (s : Labels) (a : Base × Bool) : Prop :=
  a.1 ∈ s ∨ a.1 = FreeGroup.of true ∨ a.1 = FreeGroup.of false

noncomputable def graphDist (c : Con Base) (s : Labels) (x y : c.Quotient) : ℕ :=
  sInf {n | ∃ w : Word, (∀ a ∈ w, Marked s a) ∧
    x * c.mk' (readLetters w) = y ∧ w.length = n}

def Frame (c : Con Base) (s : Labels) (A k : ℕ) (H : Subgroup c.Quotient)
    (Y : Set c.Quotient) : Prop :=
  let d := graphDist c s
  Y.Nonempty ∧
  (∃ t : Finset c.Quotient, ∀ y, y ∈ Y ↔ ∃ h ∈ H, ∃ z ∈ t, y = h*z) ∧
  (∀ h ∈ H, h ≠ 1 → ∀ x, A*k ≤ d x (h*x)) ∧
  (∀ x ∈ Y, ∀ y ∈ Y, ∀ z, d x z + d z y ≤ d x y + k / A^2 →
    ∃ u ∈ Y, d z u ≤ 2*k / A^2) ∧
  ∀ g ∉ H, ∀ u ∈ Y, ∀ v ∈ Y, ∀ x ∈ Y, ∀ y ∈ Y,
    d x (g*u) ≤ k / 1000000 → d y (g*v) ≤ k / 1000000 → d x y ≤ 20*k

def Barrier (c : Con Base) (s : Labels) (k : ℕ) (Y : Set c.Quotient)
    (R : Finset c.Quotient) : Prop :=
  let d := graphDist c s
  ∀ x y, k ≤ d x y → d x y ≤ 2*k →
    (∃ u ∈ Y, d x u ≤ k / 1000000) → (∃ v ∈ Y, d y v ≤ k / 1000000) → x⁻¹*y ∈ R

def Kills (c e : Con Base) (H : Subgroup c.Quotient) : Prop :=
  ∀ x : Base, c.mk' x ∈ H → e x 1

def Avoids (c : Con Base) (R : Finset c.Quotient) (w : Word) : Prop :=
  ∀ v : Word, List.IsInfix v w → c.mk' (readLetters v) ∉ R

def Tracks (c : Con Base) (P : Word → Prop) : Prop :=
  Set.InjOn (fun w => c.mk' (readLetters w)) {w | P w} ∧
  ∃ k : ℕ, ∀ w, P w → ∀ x : Base, c x (readLetters w) →
    w.length ≤ k * (x.toWord.length + 1)

def SmallLoss (c : Con Base) (p : Finset Requests) (R : Finset c.Quotient) (ε : ℝ) : Prop :=
  ∀ a ∈ p, ∀ v : Word, (∀ z ∈ v, z.1 ∈ a.2) → c.mk' (readLetters v) ∈ R →
    (R.card : ℝ) * ((width a.1 : ℝ) / (width a.1 : ℝ)^v.length) ≤ ε

def FillingClaim : Prop :=
  ∃ A : ℕ, 1 ≤ A ∧ ∀ (c : Con Base) (s : Labels) (p : Finset Requests)
    (B : Requests → Finset Word), Stage c p →
    (∀ a ∈ p, Tracks c (Good a.2 (B a))) →
    ∃ K : ℕ, ∀ k ≥ K, ∀ (H : Subgroup c.Quotient) (Y : Set c.Quotient)
      (R : Finset c.Quotient), Frame c s A k H Y → Barrier c s k Y R →
      ∃ e : Con Base, c ≤ e ∧ Stage e ∅ ∧ Kills c e H ∧
        ∀ a ∈ p, Tracks e (fun w => Good a.2 (B a) w ∧ Avoids c R w)

def RandomClaim : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ D : ℕ, ∃ M : ℕ, ∀ (s : Labels), M ≤ s.card →
    ∀ (c : Con Base) (p : Finset Requests), Stage c p → Separate c s → Thin c s →
    ∀ (K : ℕ) (ε : ℝ), 0 < ε →
    ∃ k ≥ K, ∃ (H : Subgroup c.Quotient) (Y : Set c.Quotient) (R : Finset c.Quotient),
      Frame c s A k H Y ∧ Barrier c s k Y R ∧ SmallLoss c p R ε ∧
      ∀ e : Con Base, c ≤ e → Kills c e H → Pattern e s D

noncomputable section
open Classical
variable {I : Type} [DecidableEq I] {s : Labels} {c : Con Base}

def endpoint (c : Con Base) (ω : I → ↥s) :
    List (I × Bool) → c.Quotient → c.Quotient
  | [], x => x
  | (i,b)::w, x => endpoint c ω w (x * c.mk' (direction (ω i).val b))

theorem endpoint_outside (ω : I → ↥s) (i : I) (a : ↥s)
    (w : List (I × Bool)) (h : i ∉ w.map Prod.fst) (x : c.Quotient) :
    endpoint c (Function.update ω i a) w x = endpoint c ω w x := by
  induction w generalizing x with
  | nil => rfl
  | cons u w ih =>
    rcases u with ⟨j,b⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [endpoint, endpoint, Function.update_of_ne (Ne.symm h.1), ih h.2]

def exchange (s : Labels) (i : I) : Equiv.Perm (↥s × (I → ↥s)) where
  toFun p := (p.2 i, Function.update p.2 i p.1)
  invFun p := (p.2 i, Function.update p.2 i p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

variable [Fintype I]

theorem resample (i : I) (f : (I → ↥s) → ℕ) :
    s.card * ∑ ω, f ω = ∑ a : ↥s, ∑ ω, f (Function.update ω i a) := by
  have key := Fintype.sum_equiv (exchange s i) (fun p => f p.2)
    (fun p => f (Function.update p.2 i p.1)) (by intro p; simp [exchange])
  simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, Nat.cast_id] using key

def hits (c : Con Base) (w : List (I × Bool)) (x : c.Quotient)
    (T : (I → ↥s) → Finset c.Quotient) :=
  ∑ ω, ∑ y ∈ T ω, if endpoint c ω w x = y then 1 else 0

theorem hits_card (w : List (I × Bool)) (x : c.Quotient)
    (T : (I → ↥s) → Finset c.Quotient) :
    hits c w x T = (Finset.univ.filter fun ω => endpoint c ω w x ∈ T ω).card := by
  rw [Finset.card_filter]
  unfold hits
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact Finset.sum_ite_eq (T ω) (endpoint c ω w x) (fun _ => 1)

theorem count_hits (w : List (I × Bool)) (x : c.Quotient)
    (T : (I → ↥s) → Finset c.Quotient) (hw : (w.map Prod.fst).Nodup)
    (hT : ∀ i ∈ w.map Prod.fst, ∀ ω a, T (Function.update ω i a) = T ω) :
    s.card ^ w.length * hits c w x T =
      ∑ ω, ∑ y ∈ T ω, routes c s y (w.map Prod.snd) x := by
  induction w generalizing x with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul]
    rfl
  | cons u w ih =>
    rcases u with ⟨i,b⟩
    rw [List.map_cons,List.nodup_cons] at hw
    have he : s.card * hits c ((i,b)::w) x T =
        ∑ a : ↥s, hits c w (x * c.mk' (direction a.val b)) T := by
      unfold hits
      rw [resample i]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ω _ => ?_
      rw [hT i (by simp) ω a]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [endpoint, Function.update_self, endpoint_outside ω i a w hw.1]
    rw [List.length_cons,pow_succ,mul_assoc,he,Finset.mul_sum]
    have hi := fun z => ih z hw.2 (fun j hj => hT j (by simp [hj]))
    simp_rw [hi]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    change _ = ∑ a ∈ s, routes c s y (w.map Prod.snd) (x * c.mk' (direction a b))
    rw [← Finset.sum_attach s,Finset.attach_eq_univ]

theorem path_bound (w : List (I × Bool)) (x : c.Quotient)
    (T : (I → ↥s) → Finset c.Quotient) (hw : (w.map Prod.fst).Nodup)
    (hT : ∀ i ∈ w.map Prod.fst, ∀ ω a, T (Function.update ω i a) = T ω)
    (N : ℕ) (hn : ∀ ω, (T ω).card ≤ N) (hs : s.Nonempty) (ht : Thin c s) :
    s.card ^ w.length * (hits c w x T)^4 ≤ (Fintype.card (I → ↥s) * N)^4 := by
  obtain ⟨a,ha⟩ := hs
  have hm : 0 < s.card := Finset.card_pos.mpr ⟨a,ha⟩
  have : Nonempty (I → ↥s) := ⟨fun _ => ⟨a,ha⟩⟩
  let f (ω : I → ↥s) := ∑ y ∈ T ω, routes c s y (w.map Prod.snd) x
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hle : s.card ^ w.length * hits c w x T ≤ Fintype.card (I → ↥s) * f u := by
    rw [count_hits w x T hw hT]
    simpa only [Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using
      (Finset.sum_le_card_nsmul Finset.univ f (f u) hu)
  have hb : (f u)^4 ≤ N^4 * (s.card^3)^w.length := by
    by_cases h : (T u).Nonempty
    · obtain ⟨y,_,hy⟩ := (T u).exists_max_image (fun y => routes c s y (w.map Prod.snd) x) h
      have hx : f u ≤ N * routes c s y (w.map Prod.snd) x := by
        refine le_trans (Finset.sum_le_card_nsmul _ _ _ hy) ?_
        rw [nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (hn u)
      have hh := ht y (w.map Prod.snd) x
      rw [List.length_map] at hh
      exact (Nat.pow_le_pow_left hx 4).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hh)
    · simp [f,Finset.not_nonempty_iff_eq_empty.mp h]
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (s.card^3)^w.length from by positivity)
  calc
    _ = (s.card ^ w.length * hits c w x T)^4 := by
      rw [← pow_mul, Nat.mul_comm 3 w.length, pow_mul]; ring
    _ ≤ (Fintype.card (I → ↥s) * f u)^4 := Nat.pow_le_pow_left hle _
    _ ≤ Fintype.card (I → ↥s)^4 * (N^4 * (s.card^3)^w.length) := by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ hb
    _ = _ := by ring

end

noncomputable section
open Classical
variable {I J Ω : Type} [Fintype I] [Fintype J] [Fintype Ω]

def Rare (K : ℕ) (P : Ω → Prop) : Prop :=
  K * (Finset.univ.filter P).card ≤ Fintype.card Ω

theorem draw [Nonempty I] [Nonempty Ω] (P : J → Ω → Prop) (Q : I → Ω → Prop)
    (hP : ∀ j, Rare (4 * Fintype.card J) (P j))
    (hQ : ∀ i, Rare 8 (Q i)) :
    ∃ ω, (∀ j, ¬ P j ω) ∧ 2 * (Finset.univ.filter fun i => Q i ω).card < Fintype.card I := by
  let n := Fintype.card I
  let m := Fintype.card Ω
  let a (ω : Ω) := (Finset.univ.filter fun j => P j ω).card
  let b (ω : Ω) := (Finset.univ.filter fun i => Q i ω).card
  have total {U : Type} [Fintype U] (R : U → Ω → Prop) (K : ℕ) (h : ∀ u, Rare K (R u)) :
      K * ∑ ω, (Finset.univ.filter fun u => R u ω).card ≤ Fintype.card U * m := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm,Finset.mul_sum]
    refine le_trans (Finset.sum_le_card_nsmul _ _ m ?_) (by simp)
    intro u _
    simpa only [Rare,Finset.card_filter] using h u
  have ha : 4 * ∑ ω, a ω ≤ m := by
    by_cases h : 0 < Fintype.card J
    · have ht := total P _ hP
      rw [Nat.mul_comm 4, mul_assoc] at ht
      exact Nat.le_of_mul_le_mul_left ht h
    · have he (ω : Ω) : a ω = 0 := by
        have hh : a ω ≤ Fintype.card J := by
          simpa only [Finset.card_univ] using Finset.card_filter_le Finset.univ (fun j => P j ω)
        omega
      simp [he]
  have hb : 8 * ∑ ω, b ω ≤ n * m := total Q _ hQ
  have hn : 0 < n := Fintype.card_pos
  have hm : 0 < m := Fintype.card_pos
  have he : ∃ ω, n * a ω + 2 * b ω < n := by
    by_contra! h
    have ht := Finset.sum_le_sum (s := Finset.univ) fun ω _ => h ω
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum] at ht
    change m * n ≤ _ at ht
    nlinarith [Nat.mul_le_mul_left n ha, Nat.mul_pos hn hm]
  obtain ⟨ω,hω⟩ := he
  refine ⟨ω, ?_, (Nat.le_add_left _ _).trans_lt hω⟩
  intro j hj
  have hp : 1 ≤ a ω := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have hle := Nat.mul_le_mul_left n hp
  rw [mul_one] at hle
  omega

variable [DecidableEq I] {s : Labels} {c : Con Base}

theorem rare_hit (w : List (I × Bool)) (x : c.Quotient)
    (T : (I → ↥s) → Finset c.Quotient) (hw : (w.map Prod.fst).Nodup)
    (hT : ∀ i ∈ w.map Prod.fst, ∀ ω a, T (Function.update ω i a) = T ω)
    (N : ℕ) (hn : ∀ ω, (T ω).card ≤ N) (hs : s.Nonempty) (ht : Thin c s)
    (K : ℕ) (hk : (K*N)^4 ≤ s.card^w.length)
    (P : (I → ↥s) → Prop) (hp : ∀ ω, P ω → endpoint c ω w x ∈ T ω) :
    Rare K P := by
  have hm : (Finset.univ.filter P).card ≤ hits c w x T := by
    rw [hits_card]
    exact Finset.card_le_card fun ω h => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hp ω (Finset.mem_filter.mp h).2⟩
  refine (Nat.mul_le_mul_left K hm).trans ?_
  by_cases hn' : 0 < N
  · have hpow : (K * hits c w x T * N)^4 ≤ (Fintype.card (I → ↥s) * N)^4 := by
      rw [mul_right_comm K, mul_pow (K*N)]
      exact (Nat.mul_le_mul_right _ hk).trans (path_bound w x T hw hT N hn hs ht)
    by_contra! h
    exact (Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_right h hn') (by decide : 4 ≠ 0)).not_ge hpow
  · have he (ω) : T ω = ∅ := Finset.card_eq_zero.mp (by have := hn ω; omega)
    simp [hits,he]

def clash (ω : I → ↥s) (i : I) (U : Finset I) : Prop := ω i ∈ U.image ω

theorem rare_collision (i : I) (U : Finset I) (hi : i ∉ U)
    (hs : 8 * U.card ≤ s.card) (hs' : s.Nonempty) :
    Rare 8 (fun ω : I → ↥s => clash ω i U) := by
  let f (ω : I → ↥s) : ℕ := if clash ω i U then 1 else 0
  have point (a : ↥s) (ω : I → ↥s) :
      f (Function.update ω i a) = if a ∈ U.image ω then 1 else 0 := by
    have he : U.image (Function.update ω i a) = U.image ω := by
      refine Finset.image_congr fun j hj => ?_
      exact Function.update_of_ne (by rintro rfl; contradiction) _ _
    have e : clash (Function.update ω i a) i U ↔ a ∈ U.image ω := by
      unfold clash
      rw [he,Function.update_self]
    by_cases ha : a ∈ U.image ω
    · rw [if_pos ha]; exact if_pos (e.mpr ha)
    · rw [if_neg ha]; exact if_neg (fun h => ha (e.mp h))
  have hh : s.card * (∑ ω, f ω) ≤ Fintype.card (I → ↥s) * U.card := by
    rw [resample i,Finset.sum_comm]
    refine le_trans (Finset.sum_le_card_nsmul _ _ U.card ?_) (by simp)
    intro ω _
    simp_rw [point]
    rw [← Finset.card_filter]
    have hm : (Finset.univ.filter fun a => a ∈ U.image ω) = U.image ω := by ext; simp
    rw [hm]
    exact Finset.card_image_le
  unfold Rare
  rw [Finset.card_filter]
  change 8 * ∑ ω, f ω ≤ _
  refine Nat.le_of_mul_le_mul_left ?_ (Finset.card_pos.mpr hs')
  calc
    _ = 8 * (s.card * ∑ ω, f ω) := by ring
    _ ≤ 8 * (Fintype.card (I → ↥s) * U.card) := Nat.mul_le_mul_left _ hh
    _ = 8 * U.card * Fintype.card (I → ↥s) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hs

end

noncomputable section
open Classical
variable {c : Con Base} {s : Labels} {x y z : c.Quotient} {r : ℕ}

theorem ev_cat (c : Con Base) (v w : Word) : ev c (v ++ w) = ev c v * ev c w := by
  simp only [ev,readLetters,List.map_append,List.prod_append,map_mul]

theorem ev_back (c : Con Base) (w : Word) : ev c (FreeGroup.invRev w) = (ev c w)⁻¹ := by
  induction w with
  | nil => rw [FreeGroup.invRev_empty,ev_nil,inv_one]
  | cons a w ih =>
    rw [FreeGroup.invRev_cons,ev_cat,ih,ev_cons,mul_inv_rev]
    congr 1
    rcases a with ⟨a,b⟩
    have h : value (a,!b) = (value (a,b))⁻¹ := by cases b <;> simp [value]
    change ev c [(a,!b)] = _
    rw [ev_cons,ev_nil,mul_one,h,map_inv]

theorem ev_original (c : Con Base) (w : List (Bool × Bool)) :
    ev c (w.map (fun a => (FreeGroup.of a.1,a.2))) = c.mk' (FreeGroup.mk w) := by
  induction w with
  | nil => exact ev_nil c
  | cons a w ih =>
    rw [List.map_cons,ev_cons,ih,← map_mul]
    rcases a with ⟨a,b⟩
    cases b <;> rfl

theorem gd_word (c : Con Base) (s : Labels) (x y : c.Quotient) :
    ∃ w : Word, (∀ a ∈ w, Marked s a) ∧ x * ev c w = y ∧ w.length = graphDist c s x y := by
  apply Nat.sInf_mem (s := {n | ∃ w : Word, (∀ a ∈ w, Marked s a) ∧
    x * ev c w = y ∧ w.length = n})
  obtain ⟨u,hu⟩ := c.mk'_surjective (x⁻¹ * y)
  refine ⟨_,u.toWord.map (fun a => (FreeGroup.of a.1,a.2)),?_,?_,rfl⟩
  · intro a ha
    obtain ⟨⟨b,t⟩,_,rfl⟩ := List.mem_map.mp ha
    cases b <;> simp [Marked]
  · rw [ev_original,FreeGroup.mk_toWord,hu,mul_inv_cancel_left]

theorem gd_le {w : Word} (hw : ∀ a ∈ w, Marked s a) (hy : x * ev c w = y) :
    graphDist c s x y ≤ w.length :=
  Nat.sInf_le (s := {n | ∃ w : Word, (∀ a ∈ w, Marked s a) ∧
    x * ev c w = y ∧ w.length = n}) ⟨w,hw,hy,rfl⟩

theorem gd_self (c : Con Base) (s : Labels) (x : c.Quotient) : graphDist c s x x = 0 :=
  Nat.eq_zero_of_le_zero (gd_le (w := []) (by simp) (by rw [ev_nil,mul_one]))

theorem gd_zero (h : graphDist c s x y = 0) : x = y := by
  obtain ⟨w,_,he,hw⟩ := gd_word c s x y
  have : w = [] := List.length_eq_zero_iff.mp (hw.trans h)
  rwa [this,ev_nil,mul_one] at he

theorem gd_symm (c : Con Base) (s : Labels) (x y : c.Quotient) :
    graphDist c s x y = graphDist c s y x := by
  have aux (a b : c.Quotient) : graphDist c s a b ≤ graphDist c s b a := by
    obtain ⟨w,hw,he,hl⟩ := gd_word c s b a
    rw [← hl,← FreeGroup.invRev_length (L₁ := w)]
    apply gd_le
    · intro d hd
      simp only [FreeGroup.invRev,List.mem_map,List.mem_reverse] at hd
      obtain ⟨f,hf,rfl⟩ := hd
      exact hw f hf
    · rw [ev_back,← he,mul_inv_cancel_right]
  exact le_antisymm (aux x y) (aux y x)

theorem gd_tri (c : Con Base) (s : Labels) (x y z : c.Quotient) :
    graphDist c s x z ≤ graphDist c s x y + graphDist c s y z := by
  obtain ⟨u,hu,he,hl⟩ := gd_word c s x y
  obtain ⟨v,hv,hf,hm⟩ := gd_word c s y z
  rw [← hl,← hm,← List.length_append]
  apply gd_le
  · intro a ha
    exact (List.mem_append.mp ha).elim (hu a) (hv a)
  · rw [ev_cat,← mul_assoc,he,hf]

theorem gd_left (c : Con Base) (s : Labels) (a x y : c.Quotient) :
    graphDist c s (a*x) (a*y) = graphDist c s x y := by
  apply le_antisymm
  · obtain ⟨w,hw,he,hl⟩ := gd_word c s x y
    rw [← hl]
    exact gd_le hw (by rw [mul_assoc,he])
  · obtain ⟨w,hw,he,hl⟩ := gd_word c s (a*x) (a*y)
    rw [← hl]
    rw [mul_assoc] at he
    exact gd_le hw (mul_left_cancel he)

theorem gd_diff (c : Con Base) (s : Labels) (x y : c.Quotient) :
    graphDist c s 1 (x⁻¹*y) = graphDist c s x y := by
  rw [← gd_left c s x 1,mul_one,mul_inv_cancel_left]

theorem gd_inv (c : Con Base) (s : Labels) (x : c.Quotient) :
    graphDist c s 1 x⁻¹ = graphDist c s 1 x := by
  rw [← gd_left c s x 1,mul_one,mul_inv_cancel,gd_symm]

theorem gd_mul (c : Con Base) (s : Labels) (x y : c.Quotient) :
    graphDist c s 1 (x*y) ≤ graphDist c s 1 x + graphDist c s 1 y := by
  simpa only [← gd_left c s x 1 y,mul_one] using gd_tri c s 1 x (x*y)

theorem gd_cut (hr : r ≤ graphDist c s x y) :
    ∃ z, graphDist c s x z = r ∧ graphDist c s x y = r + graphDist c s z y := by
  obtain ⟨w,hw,he,hl⟩ := gd_word c s x y
  let z := x * ev c (w.take r)
  have h₁ : graphDist c s x z ≤ (w.take r).length :=
    gd_le (fun a ha => hw a (by rw [← List.take_append_drop r w]; exact List.mem_append.mpr (.inl ha))) rfl
  have h₂ : graphDist c s z y ≤ (w.drop r).length := by
    apply gd_le
    · intro a ha
      exact hw a (by rw [← List.take_append_drop r w]; exact List.mem_append.mpr (.inr ha))
    · unfold z
      rw [mul_assoc,← ev_cat,List.take_append_drop,he]
  rw [List.length_take] at h₁
  rw [List.length_drop] at h₂
  have := gd_tri c s x z y
  exact ⟨z,by omega,by omega⟩

def readings (c : Con Base) (s : Labels) : ℕ → Finset c.Quotient
  | 0 => {1}
  | r+1 => insert 1 (((s ×ˢ (Finset.univ : Finset Bool)) ×ˢ readings c s r).image
      (fun p => c.mk' (value p.1) * p.2))

theorem mem_readings :
    x ∈ readings c s r ↔ ∃ w : Word, (∀ a ∈ w, a.1 ∈ s) ∧ ev c w = x ∧ w.length ≤ r := by
  induction r generalizing x with
  | zero =>
    simp [readings,ev_nil,eq_comm]
  | succ r ih =>
    rw [readings,Finset.mem_insert,Finset.mem_image]
    constructor
    · rintro (rfl|⟨⟨a,y⟩,h,rfl⟩)
      · exact ⟨[],by simp,ev_nil _,by simp⟩
      obtain ⟨ha,hy⟩ := Finset.mem_product.mp h
      obtain ⟨w,hw,rfl,hl⟩ := ih.mp hy
      refine ⟨a::w,?_,ev_cons _ _ _,Nat.succ_le_succ hl⟩
      simpa only [List.forall_mem_cons] using And.intro (Finset.mem_product.mp ha).1 hw
    · rintro ⟨_|⟨a,w⟩,hw,rfl,hl⟩
      · exact Or.inl (ev_nil _)
      refine Or.inr ⟨(a,ev c w),Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨hw a (by simp),Finset.mem_univ _⟩,ih.mpr ⟨w,?_,rfl,Nat.le_of_succ_le_succ hl⟩⟩,
        (ev_cons _ _ _).symm⟩
      exact fun b hb => hw b (List.mem_cons_of_mem _ hb)

theorem readings_bound (c : Con Base) (s : Labels) {B : ℕ} (hB : 2 ≤ B) (hs : 2*s.card ≤ B)
    (r : ℕ) : (readings c s r).card + 1 ≤ 2*B^r := by
  induction r with
  | zero => simp [readings]
  | succ r ih =>
    rw [readings]
    have ht := (Finset.card_insert_le (1 : c.Quotient)
      (((s ×ˢ (Finset.univ : Finset Bool)) ×ˢ readings c s r).image
        (fun p => c.mk' (value p.1) * p.2))).trans (Nat.add_le_add_right Finset.card_image_le 1)
    rw [Finset.card_product,Finset.card_product,Finset.card_univ,Fintype.card_bool] at ht
    have h := Nat.mul_le_mul_left B ih
    have hu := Nat.mul_le_mul_right (readings c s r).card (show s.card*2 ≤ B by omega)
    rw [mul_add,mul_one] at h
    rw [pow_succ,← mul_assoc,Nat.mul_comm (2 * B ^ r) B]
    omega

def markedSet (s : Labels) : Labels := insert (FreeGroup.of true) (insert (FreeGroup.of false) s)

def gdBall (c : Con Base) (s : Labels) (r : ℕ) := readings c (markedSet s) r

theorem mem_gdBall : x ∈ gdBall c s r ↔ graphDist c s 1 x ≤ r := by
  have h (a : Letter) : a.1 ∈ markedSet s ↔ Marked s a := by
    simp only [markedSet,Finset.mem_insert,Marked]; tauto
  rw [gdBall,mem_readings]
  simp only [h]
  constructor
  · rintro ⟨w,hw,rfl,hl⟩
    exact (gd_le hw (one_mul _)).trans hl
  · intro hx
    obtain ⟨w,hw,he,hl⟩ := gd_word c s 1 x
    rw [one_mul] at he
    exact ⟨w,hw,he,hl.le.trans hx⟩

theorem gdBall_bound (c : Con Base) (hs : 4 ≤ s.card) (r : ℕ) :
    (gdBall c s r).card ≤ 2*s.card^(2*r) := by
  have h : (markedSet s).card ≤ s.card + 2 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
  rw [pow_mul]
  exact le_trans (Nat.le_succ _) (readings_bound c (markedSet s) (by nlinarith) (by nlinarith) r)

end

noncomputable section
open Classical
variable {c : Con Base} {s : Labels} {x y : c.Quotient} {r q : ℕ}

def cloud (c : Con Base) (s : Labels) (r : ℕ) (T : Finset c.Quotient) : Finset c.Quotient :=
  ((gdBall c s r ×ˢ gdBall c s r) ×ˢ T).image (fun z => z.1.1 * z.2 * z.1.2)

theorem mem_cloud {T : Finset c.Quotient} :
    x ∈ cloud c s r T ↔ ∃ y ∈ T, ∃ a b : c.Quotient,
      graphDist c s 1 a ≤ r ∧ graphDist c s 1 b ≤ r ∧ a*y*b = x := by
  simp only [cloud,Finset.mem_image,Prod.exists,Finset.mem_product,mem_gdBall]
  constructor
  · rintro ⟨a,b,y,⟨⟨ha,hb⟩,hy⟩,h⟩
    exact ⟨y,hy,a,b,ha,hb,h⟩
  · rintro ⟨y,hy,a,b,ha,hb,h⟩
    exact ⟨a,b,y,⟨⟨ha,hb⟩,hy⟩,h⟩

theorem cloud_flip {T U : Finset c.Quotient} (hx : x ∈ T)
    (hu : x ∈ cloud c s r U) : ∃ y ∈ U, y ∈ cloud c s r T := by
  obtain ⟨y,hy,a,b,ha,hb,rfl⟩ := mem_cloud.mp hu
  exact ⟨y,hy,mem_cloud.mpr ⟨_,hx,a⁻¹,b⁻¹,by rw [gd_inv]; exact ha,
    by rw [gd_inv]; exact hb,by group⟩⟩

theorem cloud_bound (c : Con Base) (hs : 4 ≤ s.card) (r : ℕ) (T : Finset c.Quotient) :
    (cloud c s r T).card ≤ 4*s.card^(4*r)*T.card := by
  unfold cloud
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_product]
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul (gdBall_bound c hs r) (gdBall_bound c hs r)).trans ?_
  rw [show 4*r = 2*r + 2*r by omega,pow_add]
  exact le_of_eq (by ring)

theorem cloud_barrier {k : ℕ} {Y : Set c.Quotient} {T : Finset c.Quotient}
    (hr : k / 1000000 ≤ r)
    (ht : ∀ u ∈ Y, ∀ v ∈ Y,
      k ≤ 2*graphDist c s u v → 4*graphDist c s u v ≤ 9*k → u⁻¹*v ∈ T) :
    Barrier c s k Y (cloud c s r T) := by
  intro x y h₁ h₂ hx hy
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  have h₃ := gd_tri c s x u y
  have h₄ := gd_tri c s u v y
  have h₅ := gd_tri c s u x v
  have h₆ := gd_tri c s x y v
  rw [gd_symm c s v y] at h₄
  rw [gd_symm c s u x] at h₅
  exact mem_cloud.mpr ⟨_,ht u hu v hv (by omega) (by omega),x⁻¹*u,v⁻¹*y,
    by rw [gd_diff]; omega,by rw [gd_diff,gd_symm]; omega,by group⟩

def shortSet (c : Con Base) (a : Requests) (m q : ℕ) :=
  readings c a.2 (Nat.log (width a.1) (m^q))

theorem size_width (i : ℕ) : 2*sizeAt i = width i ^ 4 := by
  unfold width sizeAt
  rw [← pow_mul,← pow_succ']
  congr 1
  omega

theorem short_bound {a : Requests} (ha : a.2.card = sizeAt a.1)
    (c : Con Base) {m : ℕ} (hm : 0 < m) (q : ℕ) :
    (shortSet c a m q).card ≤ 2*m^(4*q) := by
  have hb := width_ge a.1
  have h₁ : 2 ≤ width a.1 ^ 4 := hb.trans (Nat.le_self_pow (by decide) _)
  have h₂ : 2*a.2.card ≤ width a.1 ^ 4 := by rw [ha,size_width]
  refine le_trans (Nat.le_succ _) ((readings_bound c a.2 h₁ h₂ _).trans ?_)
  apply Nat.mul_le_mul_left
  rw [← pow_mul,Nat.mul_comm 4, pow_mul, Nat.mul_comm 4 q,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by positivity)) _

theorem forbidden_target_bound {a : Requests} (ha : a.2.card = sizeAt a.1)
    (c : Con Base) (hs : 4 ≤ s.card) (q r : ℕ) :
    (cloud c s r (shortSet c a s.card q)).card ≤ 8*s.card^(4*r+4*q) := by
  refine (cloud_bound c hs r _).trans ((Nat.mul_le_mul_left _
    (short_bound ha c (show 0 < s.card by omega) q)).trans ?_)
  rw [pow_add]
  exact le_of_eq (by ring)

theorem cloud_small {p : Finset Requests} {T : Finset c.Quotient} {ε : ℝ}
    (hs : 4 ≤ s.card) (he : 0 < ε)
    (h : ∀ a ∈ p, ∀ y ∈ T, y ∉ cloud c s r (shortSet c a s.card q))
    (hb : ∀ a ∈ p, (↑(4*s.card^(4*r)*T.card * width a.1 : ℕ) : ℝ) ≤ ε * ↑(s.card^q : ℕ)) :
    SmallLoss c p (cloud c s r T) ε := by
  intro a ha v hv hv'
  have hl : Nat.log (width a.1) (s.card^q) < v.length := by
    by_contra! hh
    obtain ⟨y,hy,hy'⟩ := cloud_flip (T := shortSet c a s.card q)
      (mem_readings.mpr ⟨v,hv,rfl,hh⟩) hv'
    exact h a ha y hy hy'
  have hw := width_ge a.1
  have hle : s.card^q ≤ width a.1 ^ v.length :=
    (Nat.lt_pow_succ_log_self (by omega : 1 < width a.1) _).le.trans
      (Nat.pow_le_pow_right (by omega) hl)
  have hw' : 0 < (width a.1 : ℝ) := by exact_mod_cast (by omega : 0 < width a.1)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine le_trans ?_ ((hb a ha).trans (mul_le_mul_of_nonneg_left ?_ he.le))
  · exact_mod_cast Nat.mul_le_mul_right (width a.1) (cloud_bound c hs r T)
  · exact_mod_cast hle

end

noncomputable section
open Classical
variable {c : Con Base} {s : Labels} {k δ : ℕ} {p : Finset Requests}

def GDfour (c : Con Base) (s : Labels) (δ : ℕ) : Prop :=
  ∀ x y z w, graphDist c s x y + graphDist c s z w ≤
    max (graphDist c s x z + graphDist c s y w) (graphDist c s x w + graphDist c s y z) + δ

theorem stage_torsion (hp : Stage c p) (x : c.Quotient) (n : ℕ) (hn : 0 < n)
    (h : x ^ n = 1) : x = 1 := by
  obtain ⟨x,rfl⟩ := c.mk'_surjective x
  have he : c (x^n) 1 := c.eq.mp (show c.mk' (x^n) = c.mk' 1 by rw [map_pow,map_one,h])
  simpa only [map_one] using (show c.mk' x = c.mk' 1 from c.eq.mpr (hp.2.1 x n hn he))

theorem distant_power (hp : Stage c p) {u : c.Quotient} (hu : u ≠ 1)
    (s : Labels) (r : ℕ) : ∃ n : ℕ, r < graphDist c s 1 (u^n) := by
  have aux (i j : ℕ) (h : u^i = u^j) : i ≤ j := by
    by_contra! hh
    exact hu (stage_torsion hp u (i-j) (by omega) (by rw [pow_sub _ hh.le,h,mul_inv_cancel]))
  by_contra! h
  let B := gdBall c s r
  have he : (Finset.range (B.card+1)).card ≤ B.card :=
    Finset.card_le_card_of_injOn (fun i : ℕ => u^i)
      (fun i _ => mem_gdBall.mpr (h i))
      (fun i _ j _ hij => le_antisymm (aux i j hij) (aux j i hij.symm))
  rw [Finset.card_range] at he
  omega

theorem gd_corridor (hf : GDfour c s δ) (hk : 0 < k) {v t z : c.Quotient}
    (hv : 10*k ≤ graphDist c s 1 v)
    (ht : graphDist c s 1 t = 5*k)
    (htv : graphDist c s 1 v = 5*k + graphDist c s t v)
    (hz : graphDist c s 1 z ≤ 2*k) (hc : Commute z v) :
    graphDist c s 1 (z*t) ≤ 7*k ∧
    graphDist c s 1 (z*t) + graphDist c s (z*t) v ≤ graphDist c s 1 v + 3*δ := by
  have h₁ : graphDist c s v (z*v) ≤ 2*k := by
    rw [hc.eq]
    rw [← gd_left c s v 1 z,mul_one] at hz
    exact hz
  have h₂ := gd_tri c s 1 z (z*t)
  have h₃ := gd_tri c s z 1 (z*t)
  have h₄ := gd_tri c s (z*t) v (z*v)
  rw [← gd_left c s z 1 t,mul_one] at ht
  have h₅ := hf 1 (z*t) z (z*v)
  have h₆ := hf v (z*t) (z*v) z
  have h₇ := hf 1 (z*v) v z
  have h₉ := gd_tri c s 1 (z*v) v
  have h₁₀ := gd_tri c s v z 1
  rw [gd_symm c s (z*v) v] at h₉
  rw [gd_symm c s v 1,gd_symm c s z 1] at h₁₀
  rw [gd_symm c s z 1] at h₃
  rw [gd_left] at h₄
  have h₈ : graphDist c s z (z*v) = graphDist c s 1 v := by
    rw [← gd_left c s z 1 v,mul_one]
  rw [h₈,gd_left,gd_symm c s (z*t) z] at h₅
  rw [gd_symm c s v (z*t),gd_symm c s (z*v) z,h₈,gd_symm c s (z*t) z,gd_left] at h₆
  rw [gd_symm c s (z*v) z,h₈,gd_symm c s (z*v) v] at h₇
  omega

theorem central_count (hp : Stage c p) (hf : GDfour c s δ)
    (hk : 0 < k) {u : c.Quotient} (hu : u ≠ 1)
    (T : Finset c.Quotient) (ht : ∀ z ∈ T, graphDist c s 1 z ≤ 2*k ∧ Commute z u) :
    T.card ≤ (7*k+1)*(gdBall c s (4*δ)).card := by
  obtain ⟨n,hn⟩ := distant_power hp hu s (10*k)
  let v := u^n
  change 10*k < graphDist c s 1 v at hn
  obtain ⟨t,ht₁,ht₂⟩ := gd_cut (show 5*k ≤ graphDist c s 1 v by omega)
  have cut (i : ℕ) : ∃ y, graphDist c s 1 y = min i (graphDist c s 1 v) ∧
      graphDist c s 1 v = min i (graphDist c s 1 v) + graphDist c s y v :=
    gd_cut (min_le_right _ _)
  choose a ha hb using cut
  let j (z : c.Quotient) := graphDist c s 1 (z*t)
  let f (z : c.Quotient) := (j z,(a (j z))⁻¹ * (z*t))
  suffices T.card ≤ (Finset.range (7*k+1) ×ˢ gdBall c s (4*δ)).card by
    rwa [Finset.card_product,Finset.card_range] at this
  apply Finset.card_le_card_of_injOn f
  · intro z hz
    obtain ⟨hl,hc⟩ := ht z hz
    obtain ⟨h₁,h₂⟩ := gd_corridor hf hk hn.le ht₁ ht₂ hl (hc.pow_right n)
    have hm : min (j z) (graphDist c s 1 v) = j z := min_eq_left (by unfold j; omega)
    have h₃ := ha (j z)
    have h₄ := hb (j z)
    rw [hm] at h₃ h₄
    have h₅ := hf 1 v (a (j z)) (z*t)
    rw [gd_symm c s v (z*t),gd_symm c s v (a (j z))] at h₅
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h₁),mem_gdBall.mpr ?_⟩
    change graphDist c s 1 ((a (j z))⁻¹ * (z*t)) ≤ _
    rw [gd_diff]
    change graphDist c s 1 (a (j z)) = graphDist c s 1 (z*t) at h₃
    unfold j at *
    omega
  · intro z hz w hw h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    change j z = j w at h₁
    change (a (j z))⁻¹ * (z*t) = (a (j w))⁻¹ * (w*t) at h₂
    rw [h₁] at h₂
    exact mul_right_cancel (mul_left_cancel h₂)

end

noncomputable section
open Classical
variable {c : Con Base} {s : Labels} {k δ r : ℕ} {p : Finset Requests}

def blockEq {G : Type} [Group G] (b : Option Bool) (U V R : G) : Prop :=
  match b with
  | none => R = U * V
  | some true => U ≠ 1 ∧ R = U * R * V
  | some false => R = U * R⁻¹ * V

def centBound (c : Con Base) (s : Labels) (k δ : ℕ) : ℕ :=
  (7*k+1)*(gdBall c s (4*δ)).card

theorem centBound_pos (c : Con Base) (s : Labels) (k δ : ℕ) : 1 ≤ centBound c s k δ := by
  apply one_le_mul_of_one_le_of_one_le (by omega)
  exact Finset.card_pos.mpr ⟨1,mem_gdBall.mpr (by rw [gd_self]; omega)⟩

theorem block_count (hp : Stage c p) (hf : GDfour c s δ) (hk : 0 < k)
    (T : Finset c.Quotient) (b : Option Bool) (U V : c.Quotient)
    (ht : ∀ R ∈ T, graphDist c s 1 R ≤ k ∧ blockEq b U V R) :
    T.card ≤ centBound c s k δ := by
  have aux (u : c.Quotient) (hu : u ≠ 1)
      (h : ∀ R ∈ T, ∀ S ∈ T, Commute (R*S⁻¹) u) : T.card ≤ centBound c s k δ := by
    by_cases hn : T.Nonempty
    · obtain ⟨S,hS⟩ := hn
      let f (R : c.Quotient) := R*S⁻¹
      have hi : Set.InjOn f T := fun _ _ _ _ he => mul_right_cancel he
      rw [← Finset.card_image_of_injOn hi]
      apply central_count hp hf hk hu
      intro z hz
      obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hz
      refine ⟨(gd_mul c s R S⁻¹).trans ?_,h R hR S hS⟩
      rw [gd_inv]
      have := (ht R hR).1
      have := (ht S hS).1
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  match b with
  | none =>
    refine le_trans (Finset.card_le_one.mpr ?_) (centBound_pos _ _ _ _)
    exact fun R hR S hS => Eq.trans (ht R hR).2 (Eq.symm (ht S hS).2)
  | some true =>
    by_cases hu : U = 1
    · refine le_trans (Finset.card_le_one.mpr ?_) (centBound_pos _ _ _ _)
      exact fun R hR _ _ => False.elim ((ht R hR).2.1 hu)
    apply aux U hu
    intro R hR S hS
    have he (a : c.Quotient) (ha : a ∈ T) : U = a*V⁻¹*a⁻¹ := by
      have hh : a = U*a*V := (ht a ha).2.2
      calc
        _ = (U*a*V)*V⁻¹*a⁻¹ := by group
        _ = _ := by rw [← hh]
    change R*S⁻¹*U = U*(R*S⁻¹)
    calc
      _ = R*S⁻¹*(S*V⁻¹*S⁻¹) := by rw [← he S hS]
      _ = R*V⁻¹*R⁻¹*(R*S⁻¹) := by group
      _ = _ := by rw [← he R hR]
  | some false =>
    have he (a : c.Quotient) (ha : a ∈ T) : (a * V⁻¹)^2 = U * V⁻¹ := by
      have hh : a = U*a⁻¹*V := (ht a ha).2
      calc
        _ = (U*a⁻¹*V)*V⁻¹*(a*V⁻¹) := by rw [← hh,pow_two]
        _ = _ := by group
    by_cases hu : U*V⁻¹ = 1
    · have h (R : c.Quotient) (hR : R ∈ T) : R = V :=
        mul_inv_eq_one.mp (stage_torsion hp (R*V⁻¹) 2 (by decide) ((he R hR).trans hu))
      refine le_trans (Finset.card_le_one.mpr ?_) (centBound_pos _ _ _ _)
      exact fun R hR S hS => (h R hR).trans (h S hS).symm
    have comm (a : c.Quotient) (ha : a ∈ T) : Commute (a*V⁻¹) (U*V⁻¹) := by
      rw [← he a ha]
      exact Commute.self_pow _ _
    apply aux _ hu
    intro R hR S hS
    rw [show R*S⁻¹ = R*V⁻¹*(S*V⁻¹)⁻¹ by group]
    exact (comm R hR).mul_left (comm S hS).inv_left

def meetSet (c : Con Base) (s : Labels) (k r : ℕ) (b : Option Bool)
    (U V : c.Quotient → c.Quotient) : Finset c.Quotient :=
  (gdBall c s r ×ˢ gdBall c s r).biUnion fun z =>
    (gdBall c s k).filter (blockEq b (U z.1) (V z.2))

theorem meetSet_bound (hp : Stage c p) (hf : GDfour c s δ) (hk : 0 < k)
    (hs : 4 ≤ s.card) (r : ℕ) (b : Option Bool) (U V : c.Quotient → c.Quotient) :
    (meetSet c s k r b U V).card ≤ 4*s.card^(4*r)*centBound c s k δ := by
  unfold meetSet
  refine (Finset.card_biUnion_le_card_mul _ _ (centBound c s k δ) ?_).trans ?_
  · intro z _
    apply block_count hp hf hk _ b (U z.1) (V z.2)
    intro R hR
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hR
    exact ⟨mem_gdBall.mp hl,he⟩
  · rw [Finset.card_product]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul (gdBall_bound c hs r) (gdBall_bound c hs r)).trans ?_
    rw [show 4*r = 2*r+2*r by omega,pow_add]
    exact le_of_eq (by ring)

theorem mem_meetSet {U V : c.Quotient → c.Quotient} {b : Option Bool}
    {a d R : c.Quotient} (hl : graphDist c s 1 R ≤ k)
    (ha : graphDist c s 1 a ≤ r) (hd : graphDist c s 1 d ≤ r)
    (h : blockEq b (U a) (V d) R) : R ∈ meetSet c s k r b U V :=
  Finset.mem_biUnion.mpr ⟨(a,d),Finset.mem_product.mpr ⟨mem_gdBall.mpr ha,mem_gdBall.mpr hd⟩,
    Finset.mem_filter.mpr ⟨mem_gdBall.mpr hl,h⟩⟩

end

noncomputable section
open Classical
variable {I : Type} {c : Con Base} {s : Labels}
  {k r δ : ℕ} {p : Finset Requests}

abbrev Steps (I : Type) := List (I × Bool)

def advance (c : Con Base) (ω : I → ↥s) (w : Steps I) := endpoint c ω w 1

theorem endpoint_mul (c : Con Base) (ω : I → ↥s) (w : Steps I) (x y : c.Quotient) :
    endpoint c ω w (x*y) = x * endpoint c ω w y := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    rw [endpoint,endpoint,mul_assoc,ih]

theorem advance_cat (c : Con Base) (ω : I → ↥s) (w v : Steps I) :
    advance c ω (w++v) = advance c ω w * advance c ω v := by
  have aux (x : c.Quotient) : endpoint c ω (w++v) x = endpoint c ω v (endpoint c ω w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      rcases a with ⟨i,b⟩
      simp only [List.cons_append,endpoint,ih]
  unfold advance
  rw [aux,← endpoint_mul,mul_one]

theorem advance_one (c : Con Base) (ω : I → ↥s) (a : I × Bool) :
    advance c ω [a] = c.mk' (direction (ω a.1).val a.2) := by
  rcases a with ⟨i,b⟩
  exact one_mul _

theorem advance_rev (c : Con Base) (ω : I → ↥s) (w : Steps I) :
    advance c ω (FreeGroup.invRev w) = (advance c ω w)⁻¹ := by
  induction w with
  | nil => exact inv_one.symm
  | cons a w ih =>
    rw [FreeGroup.invRev_cons,advance_cat,ih,show a::w = [a]++w by rfl,
      advance_cat,mul_inv_rev]
    congr 1
    change advance c ω [(a.1,!a.2)] = _
    rw [advance_one,advance_one,← map_inv]
    congr 1
    cases h : a.2 <;> simp [direction]

theorem gd_advance (c : Con Base) (ω : I → ↥s) (w : Steps I) :
    graphDist c s 1 (advance c ω w) ≤ w.length := by
  induction w with
  | nil => exact (gd_self c s 1).le
  | cons a w ih =>
    have ha : graphDist c s 1 (advance c ω [a]) ≤ 1 := by
      rw [advance_one]
      refine gd_le (w := [((ω a.1).val,a.2)]) ?_ ?_
      · simp [Marked]
      · rw [one_mul,ev_cons,ev_nil,mul_one]
        rfl
    rw [show a::w = [a]++w by rfl,advance_cat,List.length_append]
    exact (gd_mul _ _ _ _).trans (Nat.add_le_add ha ih)

def middlePart (b : Option Bool) (w : Steps I) : Steps I :=
  match b with
  | none => []
  | some true => w
  | some false => FreeGroup.invRev w

def PairSplit (P Q : Steps I) : Prop :=
  ∃ (l w t l' t' : Steps I) (b : Option Bool),
    P = l++w++t ∧ Q = l'++middlePart b w++t' ∧ P.length ≤ 4*w.length ∧
    (w.map Prod.fst).Nodup ∧
    ∀ i ∈ w.map Prod.fst, i ∉ l.map Prod.fst ∧ i ∉ t.map Prod.fst ∧
      i ∉ l'.map Prod.fst ∧ i ∉ t'.map Prod.fst

def Aligned (c : Con Base) (ω : I → ↥s) (P Q : Steps I) (a : c.Quotient) : Prop :=
  ∃ (l l' t t' : Steps I) (e : I × Bool), P = l ++ e::t ∧ Q = l' ++ e::t' ∧
    advance c ω l = a * advance c ω l'

def Misaligned (c : Con Base) (r : ℕ) (P Q : Steps I) (ω : I → ↥s) : Prop :=
  ∃ a d : c.Quotient, graphDist c s 1 a ≤ r ∧ graphDist c s 1 d ≤ r ∧
    advance c ω P = a * advance c ω Q * d ∧ ¬ Aligned c ω P Q a

theorem pair_force (ω : I → ↥s) (l w t l' t' : Steps I) (b : Option Bool)
    (hw : 0 < w.length) {a d : c.Quotient}
    (he : advance c ω (l++w++t) = a * advance c ω (l'++middlePart b w++t') * d)
    (hn : ¬ Aligned c ω (l++w++t) (l'++middlePart b w++t') a) :
    blockEq b ((advance c ω l)⁻¹*a*advance c ω l')
      (advance c ω t'*d*(advance c ω t)⁻¹) (advance c ω w) := by
  simp only [advance_cat] at he
  have h : advance c ω w = (advance c ω l)⁻¹*a*advance c ω l'*
      advance c ω (middlePart b w)*(advance c ω t'*d*(advance c ω t)⁻¹) := by
    calc
      _ = (advance c ω l)⁻¹*(advance c ω l*advance c ω w*advance c ω t)*(advance c ω t)⁻¹ :=
        by group
      _ = _ := by rw [he]; group
  match b with
  | none =>
    change advance c ω w = _ * (1 : c.Quotient) * _ at h
    rw [mul_one] at h
    exact h
  | some false =>
    rw [middlePart,advance_rev] at h
    exact h
  | some true =>
    refine ⟨?_,h⟩
    intro hu
    rw [mul_assoc] at hu
    cases w with
    | nil => simp at hw
    | cons e w =>
      exact hn ⟨l,l',w++t,w++t',e,by simp,by simp [middlePart],inv_mul_eq_one.mp hu⟩

theorem rare_pair [DecidableEq I] [Fintype I] (hp : Stage c p) (hf : GDfour c s δ) (ht : Thin c s)
    (hs : 4 ≤ s.card) (hk : 0 < k) (P Q : Steps I) (hl : P.length = k)
    (hd : PairSplit P Q) (K : ℕ)
    (hK : (K * (4*s.card^(4*r)*centBound c s k δ))^4 ≤ s.card^(k/4)) :
    Rare K (Misaligned (s := s) c r P Q) := by
  obtain ⟨l,w,t,l',t',b,rfl,rfl,hw,hn,ho⟩ := hd
  rw [List.length_append,List.length_append] at hl hw
  let U (ω : I → ↥s) (a : c.Quotient) := (advance c ω l)⁻¹*a*advance c ω l'
  let V (ω : I → ↥s) (d : c.Quotient) := advance c ω t'*d*(advance c ω t)⁻¹
  let T (ω : I → ↥s) := meetSet c s k r b (U ω) (V ω)
  refine rare_hit w 1 T hn ?_ _ (fun ω => meetSet_bound hp hf hk hs r b (U ω) (V ω))
    (Finset.card_pos.mp (by omega)) ht K (hK.trans (Nat.pow_le_pow_right (by omega) (by omega))) _ ?_
  · intro i hi ω a
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ho i hi
    unfold T U V advance
    simp only [endpoint_outside ω i a l h₁,endpoint_outside ω i a t h₂,
      endpoint_outside ω i a l' h₃,endpoint_outside ω i a t' h₄]
  · rintro ω ⟨a,d,ha,hd,he,hno⟩
    exact mem_meetSet ((gd_advance c ω w).trans (by omega)) ha hd
      (pair_force ω l w t l' t' b (by omega) he hno)

end

noncomputable section
open Classical
variable {I : Type} [DecidableEq I] {c : Con Base} {s : Labels}
  {k r δ N : ℕ} {p : Finset Requests} {ε : ℝ}

def tickets (N n : ℕ) := 4*(N*(N+n+1))

def Budget (c : Con Base) (s : Labels) (p : Finset Requests) (δ k r N : ℕ) (ε : ℝ) : Prop :=
  1024*r ≤ k ∧
  tickets N p.card * 8 * centBound c s k δ ≤ s.card^(r/8) ∧
  ∀ a ∈ p, (↑(4*s.card^(4*(k/100000))*N * width a.1 : ℕ) : ℝ) ≤ ε * ↑(s.card^(k/64) : ℕ)

theorem event_power {m K C t j : ℕ} (hm : 0 < m) (hc : K*C ≤ m^(r/8))
    (hj : 4*(r/8+t) ≤ j) : (K * (C*m^t))^4 ≤ m^j := by
  rw [← mul_assoc]
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right (m^t) hc) 4).trans ?_
  rw [← pow_add,← pow_mul,Nat.mul_comm _ 4]
  exact Nat.pow_le_pow_right hm hj

theorem rare_short [Fintype I] (ht : Thin c s) (hs : 4 ≤ s.card)
    (hb : Budget c s p δ k r N ε) (w : Steps I) (hw : (w.map Prod.fst).Nodup)
    (hl : r ≤ w.length) :
    Rare (tickets N p.card) (fun ω : I → ↥s => graphDist c s 1 (advance c ω w) ≤ w.length/16) := by
  have hc : tickets N p.card * 2 ≤ s.card^(r/8) := by
    have := Nat.mul_le_mul_left (tickets N p.card * 8) (centBound_pos c s k δ)
    rw [mul_one] at this
    exact le_trans (by omega) (this.trans hb.2.1)
  refine rare_hit w 1 (fun _ => gdBall c s (w.length/16)) hw (by intros; rfl)
    _ (fun _ => gdBall_bound c hs _) (Finset.card_pos.mp (by omega)) ht _
    (event_power (by omega) hc (by omega)) _ (fun ω h => mem_gdBall.mpr h)

theorem rare_old [Fintype I] (hp : Stage c p) (ht : Thin c s) (hs : 4 ≤ s.card)
    (hb : Budget c s p δ k r N ε) (w : Steps I) (hw : (w.map Prod.fst).Nodup)
    (hl : k ≤ 2*w.length) {a : Requests} (ha : a ∈ p) :
    Rare (tickets N p.card) (fun ω : I → ↥s => advance c ω w ∈
      cloud c s (k/100000) (shortSet c a s.card (k/64))) := by
  have hc : tickets N p.card * 8 ≤ s.card^(r/8) := by
    have := Nat.mul_le_mul_left (tickets N p.card * 8) (centBound_pos c s k δ)
    rw [mul_one] at this
    exact this.trans hb.2.1
  have := hb.1
  refine rare_hit w 1 (fun _ => cloud c s (k/100000) (shortSet c a s.card (k/64))) hw
    (by intros; rfl) _ (fun _ => forbidden_target_bound (hp.2.2.2 a ha).1 c hs _ _)
    (Finset.card_pos.mp (by omega)) ht _ (event_power (by omega) hc (by omega)) _ (fun _ h => h)

theorem pair_power (hs : 4 ≤ s.card) (hb : Budget c s p δ k r N ε) :
    (tickets N p.card * (4*s.card^(4*(k/100000))*centBound c s k δ))^4 ≤ s.card^(k/4) := by
  have hr := hb.1
  have hc : tickets N p.card * (4 * centBound c s k δ) ≤ s.card^(r/8) := by
    rw [← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) hb.2.1
  rw [mul_right_comm 4]
  exact event_power (by omega) hc (by omega)

def Labelling (c : Con Base) (p : Finset Requests) (k r : ℕ) (W : Finset (Steps I))
    (ω : I → ↥s) : Prop :=
  (∀ w ∈ W, r ≤ w.length → w.length/16 < graphDist c s 1 (advance c ω w)) ∧
  (∀ w ∈ W, w.length = k → ∀ v ∈ W, v.length ≤ 80*k → ¬ Misaligned c (k/100000) w v ω) ∧
  ∀ w ∈ W, k ≤ 2*w.length → ∀ a ∈ p,
    advance c ω w ∉ cloud c s (k/100000) (shortSet c a s.card (k/64))

abbrev Lottery (W : Finset (Steps I)) (p : Finset Requests) :=
  ↥W × Option (↥W ⊕ ↥p)

def fault (c : Con Base) (s : Labels) (p : Finset Requests) (k r : ℕ) (W : Finset (Steps I))
    (j : Lottery W p) (ω : I → ↥s) : Prop :=
  match j.2 with
  | none => r ≤ j.1.val.length ∧ graphDist c s 1 (advance c ω j.1.val) ≤ j.1.val.length/16
  | some (.inl v) => j.1.val.length = k ∧ v.val.length ≤ 80*k ∧
      Misaligned c (k/100000) j.1.val v.val ω
  | some (.inr a) => k ≤ 2*j.1.val.length ∧
      advance c ω j.1.val ∈ cloud c s (k/100000) (shortSet c a.val s.card (k/64))

theorem rare_if {Ω : Type} [Fintype Ω] {K L : ℕ} (h : K ≤ L) (P : Prop) (Q : Ω → Prop)
    (hh : P → Rare L Q) : Rare K (fun ω => P ∧ Q ω) := by
  by_cases hp : P
  · simp only [hp,true_and]
    exact le_trans (Nat.mul_le_mul_right _ h) (hh hp)
  · simp [Rare,hp]

theorem label_paths [Fintype I] [Nonempty I] (hp : Stage c p) (hf : GDfour c s δ)
    (ht : Thin c s) (hs : 4 ≤ s.card) (hk : 0 < k) (hb : Budget c s p δ k r N ε)
    (U : I → Finset I) (hu : ∀ i, i ∉ U i) (hm : ∀ i, 8 * (U i).card ≤ s.card)
    (W : Finset (Steps I)) (hN : W.card ≤ N) (hw : ∀ w ∈ W, (w.map Prod.fst).Nodup)
    (hd : ∀ w ∈ W, w.length = k → ∀ v ∈ W, v.length ≤ 80*k → PairSplit w v) :
    ∃ ω : I → ↥s, Labelling c p k r W ω ∧
      2 * (Finset.univ.filter fun i => clash ω i (U i)).card < Fintype.card I := by
  have hs' := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨a,ha⟩ := hs'
  have : Nonempty (I → ↥s) := ⟨fun _ => ⟨a,ha⟩⟩
  have hn : 4*Fintype.card (Lottery W p) ≤ tickets N p.card := by
    simp only [Lottery,Fintype.card_prod,Fintype.card_option,Fintype.card_sum,Fintype.card_coe,tickets]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hN (by omega))
  have hr : ∀ j, Rare (4*Fintype.card (Lottery W p)) (fault c s p k r W j) := by
    rintro ⟨⟨w,hw'⟩,_|⟨⟨v,hv⟩|⟨a,ha⟩⟩⟩
    · exact rare_if hn _ _ (rare_short ht hs hb w (hw w hw'))
    · apply rare_if hn (w.length = k)
      intro hl
      apply rare_if le_rfl (v.length ≤ 80*k)
      intro hl'
      exact rare_pair hp hf ht hs hk w v hl (hd w hw' hl v hv hl') _ (pair_power hs hb)
    · exact rare_if hn _ _ (fun h => rare_old hp ht hs hb w (hw w hw') h ha)
  obtain ⟨ω,hω,hl⟩ := draw (fault c s p k r W) (fun i ω => clash ω i (U i)) hr
    (fun i => rare_collision i (U i) (hu i) (hm i) ⟨a,ha⟩)
  refine ⟨ω,⟨?_,?_,?_⟩,hl⟩
  · intro w hw' h
    exact lt_of_not_ge (fun hh => hω (⟨w,hw'⟩,none) ⟨h,hh⟩)
  · intro w hw' h v hv h' hh
    exact hω (⟨w,hw'⟩,some (.inl ⟨v,hv⟩)) ⟨h,h',hh⟩
  · intro w hw' h a ha hh
    exact hω (⟨w,hw'⟩,some (.inr ⟨a,ha⟩)) ⟨h,hh⟩

def pathProducts (c : Con Base) (k : ℕ) (W : Finset (Steps I)) (ω : I → ↥s) :=
  (W.filter fun w => k ≤ 2*w.length).image (advance c ω)

omit [DecidableEq I] in
theorem labelling_loss {W : Finset (Steps I)} {ω : I → ↥s}
    (hb : Budget c s p δ k r N ε) (hs : 4 ≤ s.card) (he : 0 < ε) (hN : W.card ≤ N)
    (hl : Labelling c p k r W ω) :
    SmallLoss c p (cloud c s (k/100000) (pathProducts c k W ω)) ε := by
  apply cloud_small (q := k/64) hs he
  · intro a ha y hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hw,hk⟩ := Finset.mem_filter.mp hw
    exact hl.2.2 w hw hk a ha
  · intro a ha
    refine le_trans ?_ (hb.2.2 a ha)
    have hn : (pathProducts c k W ω).card ≤ N :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hN)
    exact_mod_cast Nat.mul_le_mul_right (width a.1)
      (Nat.mul_le_mul_left (4*s.card^(4*(k/100000))) hn)

end

noncomputable section
open Classical
variable {c : Con Base} {s : Labels} {p : Finset Requests} {δ d t m k u N : ℕ} {ε : ℝ}

theorem count_scale (n b : ℕ) (hm : 2 ≤ m)
    (hn : N ≤ m^t) (hu : 32*(n+2)*(7*u+1)*b ≤ t) :
    tickets N n * 8 * ((7*(u*t)+1)*b) ≤ m^(1920*t/8) := by
  have ht : t < m^t := Nat.lt_pow_self hm
  have h₁ : N+n+1 ≤ (n+2)*m^t := by
    have h := Nat.mul_le_mul_left (n+1) (show 1 ≤ m^t by omega)
    rw [mul_one] at h
    nlinarith
  have h₂ : 7*(u*t)+1 ≤ (7*u+1)*m^t := by
    have h := Nat.mul_le_mul_left (7*u) ht.le
    nlinarith
  calc
    _ ≤ 4*(m^t*((n+2)*m^t))*8*(((7*u+1)*m^t)*b) := by
      unfold tickets
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul hn h₁))) (Nat.mul_le_mul_right _ h₂)
    _ = 32*(n+2)*(7*u+1)*b * (m^t*m^t*m^t) := by ring
    _ ≤ m^t * (m^t*m^t*m^t) := Nat.mul_le_mul_right _ (hu.trans ht.le)
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem loss_scale (hm : 2 ≤ m) (hn : N ≤ m^t) (hk : 1024*t ≤ k)
    (he : 0 < ε) {w : ℕ} (hw : (↑(4*w : ℕ) : ℝ) ≤ ε * t) :
    (↑(4*m^(4*(k/100000))*N*w : ℕ) : ℝ) ≤ ε * ↑(m^(k/64) : ℕ) := by
  have ht : t < m^t := Nat.lt_pow_self hm
  rw [show 4*m^(4*(k/100000))*N*w = 4*w*(m^(4*(k/100000))*N) by ring,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ he.le
  have h : t * (m^(4*(k/100000))*N) ≤ m^(k/64) := by
    refine (Nat.mul_le_mul ht.le (Nat.mul_le_mul_left _ hn)).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast h

theorem budget_threshold (c : Con Base) (s : Labels) (p : Finset Requests)
    (δ u : ℕ) (hu : 1024*1920 ≤ u) (hs : 2 ≤ s.card) (he : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ N ≤ s.card^t, Budget c s p δ (u*t) (1920*t) N ε := by
  let w := ∑ a ∈ p, width a.1
  obtain ⟨j,hj⟩ := exists_nat_gt ((↑(4*w : ℕ) : ℝ) / ε)
  let i := 32*(p.card+2)*(7*u+1)*(gdBall c s (4*δ)).card
  refine ⟨max i j,fun t ht N hn => ?_⟩
  obtain ⟨hi,hj'⟩ := max_le_iff.mp ht
  have h := Nat.mul_le_mul_right t hu
  rw [mul_assoc] at h
  refine ⟨h,count_scale _ _ hs hn hi,fun a ha => loss_scale hs hn (by omega) he ?_⟩
  have h₁ : width a.1 ≤ w := Finset.single_le_sum (f := fun x : Requests => width x.1)
    (fun _ _ => Nat.zero_le _) ha
  have h₂ : (↑(4*w : ℕ) : ℝ) ≤ ε * j := by
    rw [mul_comm ε]
    exact ((div_lt_iff₀ he).mp hj).le
  exact le_trans (by exact_mod_cast Nat.mul_le_mul_left 4 h₁)
    (h₂.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hj') he.le))

theorem budget_at_scale {A : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d)
    (hs : 4 ≤ s.card) (hm : d^(10000*(10^17*A^3)) ≤ s.card)
    (c : Con Base) (p : Finset Requests) (δ : ℕ) (he : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, Budget c s p δ (10^13*A^2*(1920*t)) (1920*t)
      (d^(4*(10^17*A^3*(1920*t)))) ε := by
  have hu : 1024*1920 ≤ 10^13*A^2*1920 := by
    have h : 1 ≤ A^2 := Nat.one_le_pow _ _ hA
    omega
  obtain ⟨T,hT⟩ := budget_threshold c s p δ _ hu (by omega) he
  refine ⟨T,fun t ht => ?_⟩
  rw [← mul_assoc (10^13*A^2) 1920 t]
  apply hT t ht
  refine le_trans ?_ (Nat.pow_le_pow_left hm t)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right hd
  rw [show 4*(10^17*A^3*(1920*t)) = 7680*(10^17*A^3)*t by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end

section
variable {X : Type} {d : X → X → ℕ} {δ n L t r J B i j k : ℕ} {f : ℕ → X}

structure NatFour (d : X → X → ℕ) (δ : ℕ) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  four : ∀ x y z w, d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + δ

def StepBound (d : X → X → ℕ) (f : ℕ → X) (n L : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n → d (f i) (f j) ≤ L*(j-i)

def LocalLower (d : X → X → ℕ) (f : ℕ → X) (n J r : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n → j-i ≤ 2*J → j-i ≤ 16*d (f i) (f j) + r

def Detour (d : X → X → ℕ) (f : ℕ → X) (n B : ℕ) : Prop :=
  ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ n →
    d (f i) (f j) + d (f j) (f k) ≤ d (f i) (f k) + B

theorem join_links (h : NatFour d δ) {a b c o : X} {u e : ℕ}
    (ha : d a b + u ≤ d o a + d o b + e)
    (hb : d b c + u ≤ d o b + d o c + e) :
    d a c + u ≤ d o a + d o c + (e+δ) := by
  have hh := h.four a c o b
  rw [h.symm a o,h.symm c b,h.symm c o] at hh
  omega

theorem many_links (h : NatFour d δ) (hs : StepBound d f n L)
    (hi : i ≤ j) (hj : j ≤ n) (ht : j-i ≤ 2^t) (o : X)
    (hr : ∀ k, i ≤ k → k ≤ j → r ≤ d o (f k) + L) :
    d (f i) (f j) + 2*r ≤ d o (f i) + d o (f j) + (3*L+t*δ) := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero] at ht
    have h₁ := hr i le_rfl hi
    have h₂ := hr j hi le_rfl
    have h₃ := (hs i j hi hj).trans (Nat.mul_le_mul_left L ht)
    rw [mul_one] at h₃
    omega
  | succ t ih =>
    rw [pow_succ] at ht
    let m := (i+j)/2
    have h₁ : i ≤ m := by unfold m; omega
    have h₂ : m ≤ j := by unfold m; omega
    have h₃ : m-i ≤ 2^t := by unfold m; omega
    have h₄ : j-m ≤ 2^t := by unfold m; omega
    rw [Nat.succ_mul t δ,← Nat.add_assoc (3*L)]
    exact join_links h (ih h₁ (h₂.trans hj) h₃ fun k a b => hr k a (b.trans h₂))
      (ih h₂ hj h₄ fun k a b => hr k (h₁.trans a) b)

theorem crossing (h : NatFour d δ) (hs : StepBound d f n L)
    (hi : i ≤ j) (hj : j ≤ n) (o : X) (ha : r ≤ d o (f i)) (hb : d o (f j) ≤ r) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ d o (f k) ≤ r ∧
      ∀ u, i ≤ u → u ≤ k → r ≤ d o (f u) + L := by
  have ex : ∃ u, i ≤ u ∧ d o (f u) ≤ r := ⟨j,hi,hb⟩
  let k := Nat.find ex
  obtain ⟨hk,hk'⟩ := Nat.find_spec ex
  have hkj : k ≤ j := Nat.find_min' ex ⟨hi,hb⟩
  refine ⟨k,hk,hkj,hk',?_⟩
  intro u hu hu'
  by_cases he : u = i
  · rw [he]; omega
  have h₁ : r ≤ d o (f (u-1)) := by
    by_contra! hh
    exact Nat.find_min ex (show u-1 < k by omega) ⟨by omega,hh.le⟩
  have h₂ := h.tri o (f u) (f (u-1))
  rw [h.symm (f u) (f (u-1))] at h₂
  have h₃ := hs (u-1) u (by omega) (by omega)
  rw [show u-(u-1) = 1 by omega,mul_one] at h₃
  omega

theorem crossing_back (h : NatFour d δ) (hs : StepBound d f n L)
    (hi : i ≤ j) (hj : j ≤ n) (o : X) (ha : d o (f i) ≤ r) (hb : r ≤ d o (f j)) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ d o (f k) ≤ r ∧
      ∀ u, k ≤ u → u ≤ j → r ≤ d o (f u) + L := by
  let k := Nat.findGreatest (fun u => d o (f u) ≤ r) j
  refine ⟨k,Nat.le_findGreatest hi ha,Nat.findGreatest_le _,Nat.findGreatest_spec (P := fun u => d o (f u) ≤ r) hi ha,?_⟩
  intro u hu hu'
  by_cases he : u = j
  · rw [he]; omega
  have h₁ : r ≤ d o (f (u+1)) := by
    by_contra! hh
    exact Nat.findGreatest_is_greatest (P := fun u => d o (f u) ≤ r) (show k < u+1 by omega) (by omega) hh.le
  have h₂ := h.tri o (f u) (f (u+1))
  have h₃ := hs u (u+1) (by omega) (by omega)
  rw [show u+1-u = 1 by omega,mul_one] at h₃
  omega

def detourCost (L δ t r : ℕ) := L*(16*(3*L+t*δ+2*δ)+r)+2*L+1

theorem local_detour (h : NatFour d δ) (hs : StepBound d f n L)
    (hl : LocalLower d f n J r) (ht : 2*J ≤ 2^t)
    (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ n) (hij : k-i ≤ 2*J) :
    d (f i) (f j) + d (f j) (f k) ≤ d (f i) (f k) + detourCost L δ t r := by
  let R := (d (f i) (f j) + d (f j) (f k) - d (f i) (f k))/2
  have h₁ := h.tri (f i) (f k) (f j)
  have h₂ := h.tri (f j) (f i) (f k)
  rw [h.symm (f k) (f j)] at h₁
  rw [h.symm (f j) (f i)] at h₂
  have ha : R ≤ d (f j) (f i) := by rw [h.symm]; unfold R; omega
  have hb : R ≤ d (f j) (f k) := by unfold R; omega
  have hz : d (f j) (f j) ≤ R := by rw [h.self]; omega
  obtain ⟨u,hiu,huj,hu,hu'⟩ := crossing h hs hi (hj.trans hk) (f j) ha hz
  obtain ⟨v,hjv,hvk,hv,hv'⟩ := crossing_back h hs hj hk (f j) hz hb
  have hl₁ := many_links h hs hiu (by omega) (show u-i ≤ 2^t by omega) (f j) hu'
  have hl₂ := many_links h hs hvk hk (show k-v ≤ 2^t by omega) (f j) hv'
  rw [h.symm (f i) (f u),add_comm (d (f j) (f i))] at hl₁
  rw [h.symm (f v) (f k),add_comm (d (f j) (f v))] at hl₂
  have he : d (f i) (f k) + 2*R ≤ d (f j) (f i) + d (f j) (f k) + (3*L+t*δ) := by
    rw [h.symm (f j) (f i)]
    have := h.tri (f i) (f j) (f k)
    unfold R
    omega
  have h₃ := join_links h hl₁ he
  have h₄ := join_links h h₃ (hl₂.trans (by omega))
  have h₅ := hl u v (by omega) (by omega) (by omega)
  have h₆ := Nat.mul_le_mul_left L (show v-u ≤ 16*(3*L+t*δ+2*δ)+r by omega)
  rw [show v-u = (j-u)+(v-j) by omega,mul_add] at h₆
  have h₇ := hs u j huj (by omega)
  rw [h.symm (f u) (f j)] at h₇
  have h₈ := hs j v hjv (by omega)
  have h₉ := hu' u hiu le_rfl
  have h₁₀ := hv' v le_rfl hvk
  unfold detourCost
  unfold R at *
  omega

end

section
variable {X : Type} {d : X → X → ℕ} {δ n L t r J B i j k : ℕ} {f : ℕ → X}

theorem skip_cut (h : NatFour d δ) {a u o v : X} {C : ℕ}
    (ha : d a u + d u o ≤ d a o + C)
    (hu : d u o + d o v ≤ d u v + B)
    (hd : C+B+δ < 2*d u o) : d a o + d o v ≤ d a v + (B+δ) := by
  have hh := h.four a o u v
  rw [h.symm o u] at hh
  omega

theorem all_detours (h : NatFour d δ) (hl : LocalLower d f n J r)
    (hB : ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ n → k-i ≤ 2*J →
      d (f i) (f j) + d (f j) (f k) ≤ d (f i) (f k) + B)
    (hJ : 16*(B+2*δ)+r < J) : Detour d f n (B+2*δ) := by
  intro i j k hi hj hk
  induction m : k-i using Nat.strong_induction_on generalizing i j k with
  | h m ih =>
    by_cases h₁ : i = j
    · subst i; rw [h.self]; omega
    by_cases h₂ : j = k
    · subst k; rw [h.self]; omega
    let u := max i (j-J)
    let v := min k (j+J)
    have hu : i ≤ u ∧ u ≤ j ∧ j-u ≤ J := by unfold u; omega
    have hv : j ≤ v ∧ v ≤ k ∧ v-j ≤ J := by unfold v; omega
    have ha := hB u j v hu.2.1 hv.1 (by omega) (by omega)
    have hb : d (f i) (f j) + d (f j) (f v) ≤ d (f i) (f v) + (B+δ) := by
      by_cases h₃ : i = u
      · rw [h₃]; omega
      have h₄ := ih (j-i) (by omega) i u j hu.1 hu.2.1 (by omega) rfl
      have h₅ := hl u j hu.2.1 (by omega) (by omega)
      have h₆ : j-u = J := by unfold u at *; omega
      exact skip_cut h h₄ ha (by omega)
    by_cases h₃ : k = v
    · rw [h₃]; omega
    have h₄ := ih (k-j) (by omega) j v k hv.1 hv.2.1 hk rfl
    have h₅ := hl j v hv.1 (by omega) (by omega)
    have h₆ : v-j = J := by unfold v at *; omega
    rw [h.symm (f j) (f v),h.symm (f v) (f k),h.symm (f j) (f k),add_comm] at h₄
    rw [h.symm (f i) (f j),h.symm (f j) (f v),h.symm (f i) (f v),add_comm] at hb
    rw [h.symm (f j) (f v)] at h₅
    have h₇ := skip_cut h h₄ hb (by omega)
    rw [h.symm (f k) (f j),h.symm (f j) (f i),h.symm (f k) (f i)] at h₇
    omega

theorem global_lower (hl : LocalLower d f n J r) (hd : Detour d f n B)
    (hJ : 32*(B+r) < J) (hi : i ≤ j) (hj : j ≤ n) :
    j-i ≤ 40*d (f i) (f j) + r := by
  induction m : j-i using Nat.strong_induction_on generalizing i with
  | h m ih =>
    by_cases hh : j-i ≤ 2*J
    · have := hl i j hi hj hh
      omega
    have h₁ := hl i (i+J) (by omega) (by omega) (by omega)
    have h₂ := hd i (i+J) j (by omega) (by omega) hj
    have h₃ := ih (j-(i+J)) (by omega) (i := i+J) (by omega) rfl
    omega

end

section
variable {X : Type} {d : X → X → ℕ} {δ n L t r J B i j k : ℕ} {f : ℕ → X}

theorem quadratic_exp (ht : 4 ≤ t) : t*t ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    rw [pow_succ]
    nlinarith

theorem unit_path_bounds (h : NatFour d δ) (hs : StepBound d f n 1)
    (hl : LocalLower d f n (1000*r) r) (hr : 100 ≤ r)
    (ht : 2000*r ≤ 2^t) (hδ : 100*(t*δ+δ) ≤ r) :
    Detour d f n (4*r) ∧ ∀ i j, i ≤ j → j ≤ n → j-i ≤ 40*d (f i) (f j) + r := by
  have h₁ : 2*(1000*r) ≤ 2^t := by omega
  have h₂ : detourCost 1 δ t r + 2*δ ≤ 4*r := by unfold detourCost; omega
  have h₃ := all_detours h hl (B := detourCost 1 δ t r)
    (fun _ _ _ => local_detour h hs hl h₁) (by omega)
  have h₄ : Detour d f n (4*r) := by
    intro i j k a b c
    exact (h₃ i j k a b c).trans (Nat.add_le_add_left h₂ _)
  exact ⟨h₄,fun _ _ => global_lower hl h₄ (by omega)⟩

theorem unit_path_scale (δ : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T, ∃ r, r = 1920*((δ+1)*t) ∧ 100 ≤ r ∧
      2000*r ≤ 2^t ∧ 100*(t*δ+δ) ≤ r := by
  refine ⟨3840000*(δ+1),fun t ht => ?_⟩
  refine ⟨_,rfl,?_,?_,?_⟩
  · rw [add_mul,one_mul]; omega
  · rw [show 2000*(1920*((δ+1)*t)) = 3840000*(δ+1)*t by ring]
    exact (Nat.mul_le_mul_right t ht).trans (quadratic_exp (by omega))
  · rw [add_mul,one_mul,Nat.mul_comm δ t]
    omega

end

section
variable {X : Type} {d e : X → X → ℕ} {δ n L t r J B i j k : ℕ} {f : ℕ → X}

theorem uniform_detour (δ L r : ℕ) :
    ∃ B : ℕ, ∀ {X : Type} {d : X → X → ℕ} {n : ℕ} {f : ℕ → X},
      NatFour d δ → StepBound d f n L →
      (∀ i j : ℕ, i ≤ j → j ≤ n → j-i ≤ 16*d (f i) (f j) + r) → Detour d f n B := by
  let a := 16*(L*(16*(3*L+2*δ)+r)+2*L+1+2*δ)+r
  let b := 16*L*16*δ
  let C := a+1+b
  let t := 4+2*C
  let J := C*t
  have ht : 4 ≤ t := by unfold t; omega
  have h₁ : 2*J ≤ 2^t := by
    unfold J
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 2*C ≤ t by unfold t; omega)).trans (quadratic_exp ht)
  have h₂ : 16*(detourCost L δ t r + 2*δ)+r < J := by
    have he : 16*(detourCost L δ t r + 2*δ)+r = a+b*t := by
      unfold detourCost a b
      ring
    rw [he]
    unfold J C
    rw [add_mul]
    have := Nat.le_mul_of_pos_right (a+1) (show 0 < t by omega)
    omega
  refine ⟨_,fun {X d n f} h hs hl => all_detours h (J := J) (r := r)
    (fun i j hi hj _ => hl i j hi hj) ?_ h₂⟩
  intro i j k
  exact local_detour h hs (J := J) (fun i j hi hj _ => hl i j hi hj) h₁

def Segment (e : X → X → ℕ) (f : ℕ → X) (n : ℕ) :=
  ∀ i j : ℕ, i ≤ j → j ≤ n → e (f i) (f j) = j-i

def Segments (e : X → X → ℕ) :=
  ∀ x y, ∃ f : ℕ → X, f 0 = x ∧ f (e x y) = y ∧ Segment e f (e x y)

theorem segments_of_cuts (h₀ : ∀ x y : X, e x y = 0 → x = y)
    (hs : ∀ x, e x x = 0) (ht : ∀ x y z, e x z ≤ e x y + e y z)
    (hc : ∀ x y : X, 1 ≤ e x y → ∃ a, e x a = 1 ∧ e x y = 1 + e a y) :
    Segments e := by
  intro x y
  induction hn : e x y generalizing x with
  | zero =>
    refine ⟨fun _ => x,rfl,h₀ x y hn,?_⟩
    intro i j hij hj
    rw [hs]
    omega
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := hc x y (by omega)
    obtain ⟨f,hf₁,hf₂,hf⟩ := ih a (by omega)
    let g : ℕ → X := fun
      | 0 => x
      | i+1 => f i
    refine ⟨g,rfl,hf₂,?_⟩
    intro i j hij hj
    cases j with
    | zero =>
      have : i = 0 := by omega
      rw [this,hs]
    | succ j =>
      cases i with
      | zero =>
        change e x (f j) = _
        have h₁ := ht x a (f j)
        have h₂ := ht x (f j) y
        have h₃ := hf 0 j (by omega) (by omega)
        have h₄ := hf j n (by omega) le_rfl
        rw [hf₁] at h₃
        rw [hf₂] at h₄
        omega
      | succ i =>
        change e (f i) (f j) = _
        rw [hf i j (by omega) (by omega)]
        omega

theorem pick_radius (h : NatFour d δ) (hs : StepBound d f n L)
    {R : ℕ} (hR : R ≤ d (f 0) (f n)) :
    ∃ i ≤ n, d (f 0) (f i) ≤ R ∧ R ≤ d (f 0) (f i) + L := by
  obtain ⟨i,_,hi,h₁,h₂⟩ := crossing_back h hs (Nat.zero_le n) le_rfl (f 0)
    (by rw [h.self]; omega) hR
  exact ⟨i,hi,h₁,h₂ i le_rfl hi⟩

theorem close_to_path (h : NatFour d δ) (hs : StepBound d f n L)
    (hd : Detour d f n B) {o : X} {C : ℕ}
    (ho : d (f 0) o + d o (f n) ≤ d (f 0) (f n) + C) :
    ∃ i ≤ n, d o (f i) ≤ B+C+δ+L := by
  by_cases h₁ : d (f 0) o ≤ d (f 0) (f n)
  · obtain ⟨i,hi,ha,hb⟩ := pick_radius h hs h₁
    have h₂ := hd 0 i n (Nat.zero_le _) hi le_rfl
    have h₃ := h.four (f 0) (f n) o (f i)
    rw [h.symm (f n) (f i),h.symm (f n) o] at h₃
    exact ⟨i,hi,by omega⟩
  · exact ⟨n,le_rfl,by omega⟩

end

section
variable {X : Type} {d e : X → X → ℕ} {δ n L t r J B i j k : ℕ} {f : ℕ → X}

theorem four_transfer (h : NatFour d δ) (hs : Segments e)
    (h₀ : ∀ x, e x x = 0) (h₁ : ∀ x y, e x y = e y x)
    (h₂ : ∀ x y z, e x z ≤ e x y + e y z)
    (h₃ : ∀ x y, e x y ≤ d x y) (h₄ : ∀ x y, d x y ≤ L*e x y) :
    ∃ δ' : ℕ, NatFour e δ' := by
  obtain ⟨B,hB⟩ := uniform_detour δ L 0
  have bounds {f : ℕ → X} {n : ℕ} (he : Segment e f n) :
      StepBound d f n L ∧ Detour d f n B := by
    have hb : StepBound d f n L := by
      intro i j hi hj
      rw [← he i j hi hj]
      exact h₄ _ _
    refine ⟨hb,hB h hb ?_⟩
    intro i j hi hj
    have hh := h₃ (f i) (f j)
    rw [he i j hi hj] at hh
    omega
  let C := 2*(B+(B+δ)+δ+L)
  have near (x z o : X) (hx : d x o + d o z ≤ d x z + (B+δ)) :
      e x o + e o z ≤ e x z + C := by
    obtain ⟨g,hg₀,hg₁,hg⟩ := hs x z
    obtain ⟨hb,hd⟩ := bounds hg
    obtain ⟨i,hi,hh⟩ := close_to_path h hb hd (o := o) (C := B+δ)
      (by rw [hg₀,hg₁]; exact hx)
    have h₅ := h₂ x (g i) o
    have h₆ := h₂ o (g i) z
    rw [h₁ (g i) o] at h₅
    have h₇ := hg 0 i (Nat.zero_le _) hi
    have h₈ := hg i _ hi le_rfl
    rw [hg₀] at h₇
    rw [hg₁] at h₈
    have := h₃ o (g i)
    unfold C
    omega
  refine ⟨2*C+2,⟨h₀,h₁,h₂,?_⟩⟩
  intro x y z w
  obtain ⟨g,hg₀,hg₁,hg⟩ := hs x y
  have hd := (bounds hg).2
  have either (u : X) (i : ℕ) (hi : i ≤ e x y) :
      e x (g i) + e (g i) u ≤ e x u + C ∨ e y (g i) + e (g i) u ≤ e y u + C := by
    have hv := hd 0 i _ (Nat.zero_le _) hi le_rfl
    rw [hg₀,hg₁,h.symm (g i) y] at hv
    have hh := h.four x y (g i) u
    rw [h.symm (g i) u] at hh
    by_cases hn : d x (g i) + d (g i) u ≤ d x u + (B+δ)
    · exact Or.inl (near x u _ hn)
    · apply Or.inr
      apply near
      rw [h.symm u (g i)] at hh
      omega
  have ex : ∃ i, i ≤ e x y ∧ e y (g i) + e (g i) z ≤ e y z + C :=
    ⟨e x y,le_rfl,by rw [hg₁,h₀]; omega⟩
  let i := Nat.find ex
  have hi : i ≤ e x y := (Nat.find_spec ex).1
  have hy : e y (g i) + e (g i) z ≤ e y z + C := (Nat.find_spec ex).2
  have hx : e x (g i) + e (g i) z ≤ e x z + C + 2 := by
    by_cases hz : i = 0
    · rw [hz,hg₀,h₀]; omega
    have hn : ¬ e y (g (i-1)) + e (g (i-1)) z ≤ e y z + C :=
      fun h => Nat.find_min ex (show i-1 < i by omega) ⟨by omega,h⟩
    have hh := (either z (i-1) (by omega)).resolve_right hn
    have h₅ := h₂ x (g (i-1)) (g i)
    have h₆ := h₂ (g i) (g (i-1)) z
    rw [h₁ (g i) (g (i-1))] at h₆
    have h₇ := hg (i-1) i (by omega) hi
    omega
  have h₅ := h₂ z (g i) w
  rw [h₁ z (g i)] at h₅
  have h₆ := h₂ x (g i) y
  rw [h₁ (g i) y] at h₆
  have h₇ := either w i hi
  omega

end

noncomputable section
variable {c : Con Base} {s : Labels} {p : Finset Requests}

theorem md_natFour {δ : ℕ} (hf : Four c δ) : NatFour (md c) δ := by
  refine ⟨?_,md_symm c,?_,hf⟩
  · intro x
    rw [md,inv_mul_cancel,len_one]
  · intro x y z
    have h := len_mul c (x⁻¹*y) (y⁻¹*z)
    rw [mul_assoc,mul_inv_cancel_left] at h
    exact h

theorem gd_natFour {δ : ℕ} (hf : GDfour c s δ) : NatFour (graphDist c s) δ :=
  ⟨gd_self c s,gd_symm c s,gd_tri c s,hf⟩

theorem gd_segments (c : Con Base) (s : Labels) : Segments (graphDist c s) :=
  segments_of_cuts (fun _ _ h => gd_zero h) (gd_self c s) (gd_tri c s) (fun _ _ h => gd_cut h)

theorem gd_le_md (c : Con Base) (s : Labels) (x y : c.Quotient) :
    graphDist c s x y ≤ md c x y := by
  obtain ⟨u,hu,hl⟩ := len_rep c (x⁻¹*y)
  let w := u.toWord.map (fun a => (FreeGroup.of a.1,a.2))
  have hw : w.length = md c x y := by unfold w; rw [List.length_map]; exact hl
  rw [← hw]
  apply gd_le
  · intro a ha
    obtain ⟨⟨b,t⟩,_,rfl⟩ := List.mem_map.mp ha
    cases b <;> simp [Marked]
  · unfold w
    rw [ev_original,FreeGroup.mk_toWord,hu,mul_inv_cancel_left]

theorem md_le_gd (c : Con Base) (s : Labels) :
    ∃ L : ℕ, ∀ x y : c.Quotient, md c x y ≤ L * graphDist c s x y := by
  let L := ∑ a ∈ markedSet s, FreeGroup.norm a
  have aux (w : Word) (hw : ∀ a ∈ w, Marked s a) : len c (ev c w) ≤ L * w.length := by
    induction w with
    | nil => rw [ev_nil,len_one]; omega
    | cons a w ih =>
      have ha : a.1 ∈ markedSet s := by
        have := hw a (by simp)
        simp only [markedSet,Finset.mem_insert,Marked] at *
        tauto
      have hl : FreeGroup.norm a.1 ≤ L := Finset.single_le_sum (f := FreeGroup.norm)
        (fun _ _ => Nat.zero_le _) ha
      have hv : FreeGroup.norm (value a) ≤ L := by
        unfold value
        split
        · exact hl
        · rwa [FreeGroup.norm_inv_eq]
      rw [ev_cons,List.length_cons,Nat.mul_succ,add_comm]
      exact (len_mul _ _ _).trans (Nat.add_le_add ((len_mk_le _ _).trans hv)
        (ih fun b hb => hw b (List.mem_cons_of_mem _ hb)))
  refine ⟨L,fun x y => ?_⟩
  obtain ⟨w,hw,he,hl⟩ := gd_word c s x y
  rw [md,← hl,← he,inv_mul_cancel_left]
  exact aux w hw

theorem gd_hyperbolic (hp : Stage c p) (s : Labels) : ∃ δ : ℕ, GDfour c s δ := by
  obtain ⟨δ,hf⟩ := four_of_stage hp
  obtain ⟨L,hL⟩ := md_le_gd c s
  obtain ⟨δ',hf'⟩ := four_transfer (md_natFour hf) (gd_segments c s)
    (gd_self c s) (gd_symm c s) (gd_tri c s) (gd_le_md c s) hL
  exact ⟨δ',hf'.four⟩

end

section
variable {V I : Type}

structure Diagram (V I : Type) where
  root : V
  left : I → V
  right : I → V

def src (G : Diagram V I) (a : I × Bool) := if a.2 then G.left a.1 else G.right a.1
def dst (G : Diagram V I) (a : I × Bool) := if a.2 then G.right a.1 else G.left a.1

def Travels (G : Diagram V I) : V → Steps I → V → Prop
  | x, [], y => x = y
  | x, a::w, y => x = src G a ∧ Travels G (dst G a) w y

def ShortWalk (G : Diagram V I) (k : ℕ) (W : Finset (Steps I)) : Prop :=
  ∀ x y w, Travels G x w y → FreeGroup.IsReduced w → w.length ≤ 100*k → w ∈ W

def LongCycle (G : Diagram V I) (g : ℕ) : Prop :=
  ∀ x w, Travels G x w x → FreeGroup.IsReduced w → w ≠ [] → g ≤ w.length

structure Blueprint [Fintype V] [Fintype I] (G : Diagram V I) (U : I → Finset I)
    (W : Finset (Steps I)) (d D g k : ℕ) : Prop where
  density : 4*D*Fintype.card V < Fintype.card I
  connected : ∀ x, ∃ w, Travels G G.root w x
  girth : LongCycle G g
  covers : ShortWalk G k W
  size : W.card ≤ d^(4*g)
  simple : ∀ w ∈ W, (w.map Prod.fst).Nodup
  splits : ∀ w ∈ W, w.length = k → ∀ v ∈ W, v.length ≤ 80*k → PairSplit w v
  avoid : ∀ i, i ∉ U i
  few : ∀ i, (U i).card ≤ 2*d
  conflict : ∀ i j, i ≠ j → G.left i = G.left j ∨ G.right i = G.right j → j ∈ U i

def GraphGoal : Prop :=
  ∀ D : ℕ, ∃ d ≥ 2, ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ k : ℕ, 6 ≤ k → 300*k ≤ g →
    ∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (G : Diagram V I)
      (U : I → Finset I) (W : Finset (Steps I)), Blueprint G U W d D g k

variable {G : Diagram V I} {x y z : V} {u v w : Steps I}

theorem reduced_piece (h : FreeGroup.IsReduced w) (hu : List.IsInfix u w) :
    FreeGroup.IsReduced u := by
  obtain ⟨l,t,rfl⟩ := hu
  unfold FreeGroup.IsReduced at *
  simp only [List.isChain_append] at h
  tauto

theorem travels_cat : Travels G x (u++v) y ↔ ∃ z, Travels G x u z ∧ Travels G z v y := by
  induction u generalizing x with
  | nil => simp [Travels]
  | cons a u ih => simp only [List.cons_append,Travels,ih]; tauto

theorem Travels.cat (hu : Travels G x u y) (hv : Travels G y v z) : Travels G x (u++v) z :=
  travels_cat.mpr ⟨y,hu,hv⟩

theorem Travels.back (hw : Travels G x w y) : Travels G y (FreeGroup.invRev w) x := by
  induction w generalizing x with
  | nil => exact Eq.symm hw
  | cons a w ih =>
    rw [Travels] at hw
    rw [FreeGroup.invRev_cons]
    apply (ih hw.2).cat
    rw [hw.1]
    rcases a with ⟨i,b⟩
    cases b <;> simp [FreeGroup.invRev,Travels,src,dst]

theorem Travels.unique (h : Travels G x w y) (h' : Travels G x w z) : y = z := by
  induction w generalizing x with
  | nil => exact Eq.trans (Eq.symm h) h'
  | cons a w ih =>
    rw [Travels] at h h'
    exact ih h.2 h'.2

theorem Travels.inner (hw : Travels G x w y) (hu : List.IsInfix u w) :
    ∃ a b, Travels G a u b := by
  obtain ⟨l,t,rfl⟩ := hu
  obtain ⟨b,hl,_⟩ := travels_cat.mp hw
  obtain ⟨a,_,ha⟩ := travels_cat.mp hl
  exact ⟨a,b,ha⟩

theorem Travels.rep (h : Travels G x w x) (n : ℕ) :
    Travels G x (List.replicate n w).flatten x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatten_cons]; exact h.cat ih

variable {c : Con Base} {s : Labels}

theorem advance_rep (c : Con Base) (ω : I → ↥s) (w : Steps I) (n : ℕ) :
    advance c ω (List.replicate n w).flatten = (advance c ω w)^n ∧
    (List.replicate n w).flatten.length = n*w.length := by
  induction n with
  | zero => rw [pow_zero,zero_mul]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,advance_cat,List.length_append,ih.1,ih.2,
      pow_succ',Nat.succ_mul,add_comm]
    exact ⟨rfl,rfl⟩

theorem step_preserves (c : Con Base) (ω : I → ↥s) (h : FreeGroup.Red.Step u v)
    (hu : Travels G x u y) : Travels G x v y ∧ advance c ω v = advance c ω u := by
  cases h with
  | @not l t i b =>
    obtain ⟨z,hl,hz⟩ := travels_cat.mp hu
    rw [Travels,Travels] at hz
    constructor
    · apply hl.cat
      rw [hz.1]
      have he : src G (i,b) = dst G (i,!b) := by cases b <;> rfl
      rw [he]
      exact hz.2.2
    · have eq : (i,b)::(i,!b)::t = [(i,b)] ++ FreeGroup.invRev [(i,b)] ++ t := rfl
      rw [eq,advance_cat,advance_cat,advance_cat,advance_cat,advance_rev,mul_inv_cancel,one_mul]

theorem walk_reduce [DecidableEq I] (c : Con Base) (ω : I → ↥s) (hw : Travels G x w y) :
    Travels G x (FreeGroup.reduce w) y ∧ advance c ω (FreeGroup.reduce w) = advance c ω w := by
  have h : Relation.ReflTransGen FreeGroup.Red.Step w (FreeGroup.reduce w) := FreeGroup.reduce.red
  generalize FreeGroup.reduce w = v at h ⊢
  induction h with
  | refl => exact ⟨hw,rfl⟩
  | tail _ hs ih =>
    obtain ⟨ht,he⟩ := step_preserves c ω hs ih.1
    exact ⟨ht,he.trans ih.2⟩

theorem reduced_walk [DecidableEq I] (c : Con Base) (ω : I → ↥s) (hw : Travels G x w y) :
    ∃ v, Travels G x v y ∧ FreeGroup.IsReduced v ∧ advance c ω v = advance c ω w := by
  obtain ⟨hv,he⟩ := walk_reduce c ω hw
  exact ⟨_,hv,FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem,he⟩

theorem walk_powers [DecidableEq I] (c : Con Base) (ω : I → ↥s) {g : ℕ}
    (hg : LongCycle G g) (hw : Travels G x w x) (hr : FreeGroup.IsReduced w)
    (hn : advance c ω w ≠ 1) (n : ℕ) :
    ∃ v, Travels G x v x ∧ FreeGroup.IsReduced v ∧ advance c ω v = advance c ω w ^ (n+1) ∧
      (n+1)*g ≤ v.length := by
  let l := FreeGroup.reduceCyclically.conjugator w
  let u := FreeGroup.reduceCyclically w
  have he : l ++ u ++ FreeGroup.invRev l = w :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically w
  have hne : u ≠ [] := by
    intro hz
    apply hn
    rw [← he,hz,List.append_nil,advance_cat,advance_rev,mul_inv_cancel]
  have hu : FreeGroup.IsReduced u := (FreeGroup.reduceCyclically.isCyclicallyReduced hr).isReduced
  have hl : g ≤ u.length := by
    rw [← he] at hw
    obtain ⟨a,ha,hl⟩ := travels_cat.mp hw
    obtain ⟨b,hb,hu'⟩ := travels_cat.mp ha
    have hh := hl.back
    rw [FreeGroup.invRev_invRev] at hh
    have hab := hh.unique hb
    rw [← hab] at hu'
    exact hg _ _ hu' hu hne
  obtain ⟨hv,hv'⟩ := walk_reduce c ω (hw.rep (n+1))
  refine ⟨_,hv,FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem,
    hv'.trans (advance_rep c ω w (n+1)).1,?_⟩
  rw [FreeGroup.reduceCyclically.reduce_flatten_replicate_succ hr,List.length_append,
    List.length_append,(advance_rep c ω u (n+1)).2]
  have := Nat.mul_le_mul_left (n+1) hl
  omega

end

noncomputable section
open Classical
variable {V I : Type} {G : Diagram V I} {x y z : V} {u v w : Steps I}
  {c : Con Base} {s : Labels} {ω : I → ↥s}

def AtVertex (G : Diagram V I) (c : Con Base) (ω : I → ↥s) (x : V) (a : c.Quotient) : Prop :=
  ∃ w, Travels G G.root w x ∧ advance c ω w = a

def developed (G : Diagram V I) (c : Con Base) (ω : I → ↥s) : Set c.Quotient :=
  {a | ∃ x, AtVertex G c ω x a}

theorem root_path (G : Diagram V I) (c : Con Base) (ω : I → ↥s) :
    AtVertex G c ω G.root 1 := ⟨[],rfl,rfl⟩

theorem AtVertex.follow {a : c.Quotient} (h : AtVertex G c ω x a) (hw : Travels G x w y) :
    AtVertex G c ω y (a * advance c ω w) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨_,hu.cat hw,advance_cat c ω u w⟩

def loops (G : Diagram V I) (c : Con Base) (ω : I → ↥s) : Subgroup c.Quotient where
  carrier := {a | AtVertex G c ω G.root a}
  one_mem' := root_path _ _ _
  mul_mem' := by
    rintro a _ ha ⟨u,hu,rfl⟩
    exact AtVertex.follow ha hu
  inv_mem' := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,hu.back,advance_rev c ω u⟩

theorem same_vertex {a b : c.Quotient} (h : AtVertex G c ω x a) (h' : AtVertex G c ω x b) :
    a*b⁻¹ ∈ loops G c ω := by
  obtain ⟨w,hw,rfl⟩ := h'
  rw [← advance_rev]
  exact h.follow hw.back

theorem finite_orbits [Fintype V] (G : Diagram V I) (c : Con Base) (ω : I → ↥s)
    (hc : ∀ x, ∃ w, Travels G G.root w x) :
    ∃ t : Finset c.Quotient, ∀ y, y ∈ developed G c ω ↔
      ∃ h ∈ loops G c ω, ∃ z ∈ t, y = h*z := by
  choose u hu using hc
  refine ⟨Finset.univ.image (fun x => advance c ω (u x)),fun y => ?_⟩
  constructor
  · rintro ⟨x,hx⟩
    have ha : AtVertex G c ω x (advance c ω (u x)) := ⟨_,hu x,rfl⟩
    exact ⟨_,same_vertex hx ha,_,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,
      (inv_mul_cancel_right _ _).symm⟩
  · rintro ⟨h,hh,z,hz,rfl⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x,AtVertex.follow hh (hu x)⟩

theorem join_developed [DecidableEq I] {a b : c.Quotient}
    (ha : a ∈ developed G c ω) (hb : b ∈ developed G c ω) :
    ∃ x y w, AtVertex G c ω x a ∧ Travels G x w y ∧ FreeGroup.IsReduced w ∧
      a * advance c ω w = b := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,v,hv,rfl⟩ := hb
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨w,hw,hr,he⟩ := reduced_walk c ω (hu.back.cat hv)
  refine ⟨x,y,w,⟨u,hu,rfl⟩,hw,hr,?_⟩
  rw [he,advance_cat,advance_rev,mul_inv_cancel_left]

theorem at_edge {a : c.Quotient} {e : I × Bool} (ha : AtVertex G c ω x a)
    (hw : Travels G x (u++e::v) y) : AtVertex G c ω (src G e) (a * advance c ω u) := by
  obtain ⟨z,hz,hv⟩ := travels_cat.mp hw
  rw [Travels] at hv
  rw [← hv.1]
  exact ha.follow hz

theorem aligned_loop {a b g : c.Quotient} {z' : V}
    (ha : AtVertex G c ω x a) (hu : Travels G x u y)
    (hb : AtVertex G c ω z b) (hv : Travels G z v z')
    (hh : Aligned c ω u v (a⁻¹ * (g*b))) : g ∈ loops G c ω := by
  obtain ⟨l,l',t,t',e,rfl,rfl,he⟩ := hh
  have hh' := same_vertex (at_edge ha hu) (at_edge hb hv)
  rw [he,show a*(a⁻¹*(g*b)*advance c ω l')*(b*advance c ω l')⁻¹ = g by group] at hh'
  exact hh'

end

noncomputable section
open Classical
variable {V I : Type} {G : Diagram V I} {s : Labels} {c e : Con Base} {D : ℕ}
  {ω : I → ↥s} {U : I → Finset I}

theorem vertex_map (hc : ∀ x, ∃ w, Travels G G.root w x)
    (h : Kills c e (loops G c ω)) :
    ∃ v : V → Base, ∀ i, e (v (G.left i) * (ω i).val) (v (G.right i)) := by
  choose u hu using hc
  choose v hv using fun x => c.mk'_surjective (advance c ω (u x))
  have ha (x) : AtVertex G c ω x (c.mk' (v x)) := ⟨_,hu x,(hv x).symm⟩
  refine ⟨v,fun i => ?_⟩
  have ht : Travels G (G.left i) [(i,true)] (G.right i) := ⟨rfl,rfl⟩
  have hh := same_vertex ((ha _).follow ht) (ha (G.right i))
  rw [advance_one] at hh
  have hk : c.mk' (v (G.left i) * (ω i).val * (v (G.right i))⁻¹) ∈ loops G c ω := by
    rw [map_mul,map_inv,map_mul]
    exact hh
  have he : e.mk' (v (G.left i) * (ω i).val * (v (G.right i))⁻¹) = e.mk' 1 := e.eq.mpr (h _ hk)
  rw [map_mul,map_inv,map_one,mul_inv_eq_one] at he
  exact e.eq.mp he

theorem diagram_pattern [Fintype V] [Fintype I]
    (hc : ∀ x, ∃ w, Travels G G.root w x)
    (hd : 4*D*Fintype.card V < Fintype.card I)
    (hu : ∀ i j, i ≠ j → G.left i = G.left j ∨ G.right i = G.right j → j ∈ U i)
    (hl : 2*(Finset.univ.filter fun i => clash ω i (U i)).card < Fintype.card I)
    (h : Kills c e (loops G c ω)) : Pattern e s D := by
  obtain ⟨v,hv⟩ := vertex_map hc h
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let T := Finset.univ.filter fun i => ¬ clash ω i (U i)
  let b := Fintype.equivFin V
  let f (i : I) := (b (G.left i),(ω i).val)
  let g (i : I) := (b (G.right i),(ω i).val)
  have he (i : I) (hi : i ∈ T) (j : I) (ha : G.left i = G.left j ∨ G.right i = G.right j)
      (hb : (ω i).val = (ω j).val) : i = j := by
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (Finset.mem_image.mpr ⟨j,hu i j hn ha,Subtype.ext hb.symm⟩)
  have hf : Set.InjOn f T := by
    intro i hi j _ hij
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hij
    exact he i hi j (Or.inl (b.injective h₁)) h₂
  have hg : Set.InjOn g T := by
    intro i hi j _ hij
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hij
    exact he i hi j (Or.inr (b.injective h₁)) h₂
  let a := Function.invFunOn f (T : Set I)
  let target := fun z => b (G.right (a z))
  have ht (i : I) (hi : i ∈ T) : target (f i) = b (G.right i) := by
    have hh : a (f i) = i := hf.leftInvOn_invFunOn hi
    unfold target
    rw [hh]
  refine ⟨Fintype.card V,fun z => v (b.symm z),T.image f,target,?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn hf]
    have ht' := Finset.univ.card_filter_add_card_filter_not fun i => clash ω i (U i)
    rw [Finset.card_univ] at ht'
    unfold T
    rw [show 4*D*Fintype.card V = 2*(2*D*Fintype.card V) by ring] at hd
    omega
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨(ω i).property,?_⟩
    rw [ht i hi]
    simp only [f,Equiv.symm_apply_apply]
    exact hv i
  · intro z hz w hw hzw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    change (target (f i),(ω i).val) = (target (f j),(ω j).val) at hzw
    rw [ht i hi,ht j hj] at hzw
    exact congrArg f (hg hi hj hzw)

end

noncomputable section
open Classical
variable {V I : Type} {G : Diagram V I} {x y : V} {w : Steps I} {c : Con Base}
  {s : Labels} {ω : I → ↥s} {r k δ g : ℕ} {W : Finset (Steps I)} {p : Finset Requests}

structure Chart (G : Diagram V I) (c : Con Base) (p : Finset Requests)
    (W : Finset (Steps I)) (ω : I → ↥s) (k r δ : ℕ) : Prop where
  four : GDfour c s δ
  covers : ShortWalk G k W
  labels : Labelling c p k r W ω
  high : 100 ≤ r
  large : 10000000*r ≤ k
  scale : ∃ t : ℕ, 2000*r ≤ 2^t ∧ 100*(t*δ+δ) ≤ r

def traceAt (c : Con Base) (ω : I → ↥s) (a : c.Quotient) (w : Steps I) (i : ℕ) :=
  a * advance c ω (w.take i)

theorem trace_start (c : Con Base) (ω : I → ↥s) (a : c.Quotient) (w : Steps I) :
    traceAt c ω a w 0 = a := mul_one a

theorem trace_end (c : Con Base) (ω : I → ↥s) (a : c.Quotient) (w : Steps I) :
    traceAt c ω a w w.length = a * advance c ω w := by simp [traceAt]

theorem trace_mem {a : c.Quotient} (ha : AtVertex G c ω x a) (hw : Travels G x w y)
    (i : ℕ) : traceAt c ω a w i ∈ developed G c ω := by
  rw [← List.take_append_drop i w] at hw
  obtain ⟨z,hz,_⟩ := travels_cat.mp hw
  exact ⟨z,ha.follow hz⟩

theorem trace_infix (c : Con Base) (ω : I → ↥s) (a : c.Quotient) (w : Steps I)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ w.length) :
    ∃ u : Steps I, List.IsInfix u w ∧ u.length = j-i ∧
      graphDist c s (traceAt c ω a w i) (traceAt c ω a w j) = graphDist c s 1 (advance c ω u) := by
  let u := (w.drop i).take (j-i)
  have ht : w.take j = w.take i ++ u := by
    unfold u
    rw [← List.take_add,Nat.add_sub_of_le hi]
  refine ⟨u,⟨w.take i,w.drop j,by rw [← ht,List.take_append_drop]⟩,?_,?_⟩
  · unfold u
    rw [List.length_take,List.length_drop]
    omega
  · unfold traceAt
    rw [ht,advance_cat,← mul_assoc,← gd_left c s (a*advance c ω (w.take i)) 1,mul_one]

theorem trace_steps (c : Con Base) (ω : I → ↥s) (a : c.Quotient) (w : Steps I) :
    StepBound (graphDist c s) (traceAt c ω a w) w.length 1 := by
  intro i j hi hj
  obtain ⟨u,_,hu,he⟩ := trace_infix c ω a w hi hj
  rw [he,one_mul,← hu]
  exact gd_advance c ω _

theorem Chart.bounds (h : Chart G c p W ω k r δ) (a : c.Quotient) (hw : Travels G x w y)
    (hr : FreeGroup.IsReduced w) :
    Detour (graphDist c s) (traceAt c ω a w) w.length (4*r) ∧
    w.length ≤ 40*graphDist c s 1 (advance c ω w) + r := by
  obtain ⟨t,ht,hδ⟩ := h.scale
  have hl : LocalLower (graphDist c s) (traceAt c ω a w) w.length (1000*r) r := by
    intro i j hi hj he
    obtain ⟨u,hu,hl,hd⟩ := trace_infix c ω a w hi hj
    rw [hd]
    by_cases hn : r ≤ u.length
    · obtain ⟨z,b,hb⟩ := hw.inner hu
      have := h.large
      have hm := h.covers z b u hb (reduced_piece hr hu) (by omega)
      have := h.labels.1 u hm hn
      omega
    · omega
  obtain ⟨hb,hh⟩ := unit_path_bounds (gd_natFour h.four) (trace_steps c ω a w) hl h.high ht hδ
  have he := hh 0 w.length (by omega) le_rfl
  rw [trace_start,trace_end,Nat.sub_zero] at he
  rw [← gd_left c s a 1,mul_one]
  exact ⟨hb,he⟩

theorem gd_power (c : Con Base) (s : Labels) (a x : c.Quotient) (n : ℕ) :
    graphDist c s x (a^n*x) ≤ n*graphDist c s x (a*x) := by
  induction n with
  | zero => simp only [pow_zero,one_mul,gd_self,zero_mul,le_refl]
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.succ_mul]
    apply (gd_tri _ _ _ (a^n*x) _).trans
    rw [gd_left]
    exact Nat.add_le_add_right ih _

theorem Chart.moves [DecidableEq I] (h : Chart G c p W ω k r δ) (hg : LongCycle G g)
    {a : c.Quotient} (ha : a ∈ loops G c ω) (hne : a ≠ 1) (b : c.Quotient) :
    g ≤ 40*graphDist c s b (a*b) := by
  obtain ⟨w,hw,rfl⟩ := ha
  obtain ⟨u,hu,hr,he⟩ := reduced_walk c ω hw
  rw [← he] at hne ⊢
  let a := advance c ω u
  let n := 80*graphDist c s 1 b + r
  obtain ⟨v,hv,hv',hv'',hn⟩ := walk_powers c ω hg hu hr hne n
  have hb := (h.bounds 1 hv hv').2
  rw [hv''] at hb
  have h₁ := gd_tri c s 1 b (a^(n+1))
  have h₂ := gd_tri c s b (a^(n+1)*b) (a^(n+1))
  have h₃ : graphDist c s (a^(n+1)*b) (a^(n+1)) = graphDist c s 1 b := by
    rw [← gd_left c s (a^(n+1)) 1,mul_one,gd_symm]
  rw [h₃] at h₂
  have h₄ := gd_power c s a b (n+1)
  by_contra! hh
  have h₅ := Nat.mul_le_mul_left (n+1) hh
  change (n+1)*(40*graphDist c s b (a*b)+1) ≤ _ at h₅
  rw [mul_add,mul_one,mul_left_comm (n+1) 40] at h₅
  change v.length ≤ 40*graphDist c s 1 (a^(n+1)) + r at hb
  have h₆ : n = 80*graphDist c s 1 b + r := rfl
  omega

end

noncomputable section
open Classical
variable {V I : Type} [DecidableEq I] {G : Diagram V I} {x y : V}
  {c : Con Base} {s : Labels} {ω : I → ↥s} {r k δ g A : ℕ} {W : Finset (Steps I)}
  {p : Finset Requests} {a b z : c.Quotient}

theorem Chart.projects (h : Chart G c p W ω k r δ)
    (ha : a ∈ developed G c ω) (hb : b ∈ developed G c ω) {C : ℕ}
    (hz : graphDist c s a z + graphDist c s z b ≤ graphDist c s a b + C) :
    ∃ u ∈ developed G c ω, graphDist c s z u ≤ 4*r+C+δ+1 := by
  obtain ⟨x,y,w,hx,hw,hr,he⟩ := join_developed ha hb
  have hd := (h.bounds a hw hr).1
  obtain ⟨i,hi,hu⟩ := close_to_path (gd_natFour h.four) (trace_steps c ω a w) hd (o := z)
    (C := C) (by rw [trace_start,trace_end,he]; exact hz)
  exact ⟨_,trace_mem hx hw i,hu⟩

theorem Chart.barrier (h : Chart G c p W ω k r δ) :
    Barrier c s k (developed G c ω) (cloud c s (k/100000) (pathProducts c k W ω)) := by
  apply cloud_barrier (by omega)
  intro a ha b hb h₁ h₂
  obtain ⟨x,y,w,hx,hw,hr,he⟩ := join_developed ha hb
  have he' : advance c ω w = a⁻¹*b := eq_inv_mul_iff_mul_eq.mpr he
  have hd := (h.bounds 1 hw hr).2
  have hl := gd_advance c ω w
  rw [he',gd_diff] at hd hl
  have := h.large
  exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr
    ⟨h.covers x y w hw hr (by omega),by omega⟩,he'⟩

theorem translated_excess (c : Con Base) (s : Labels) {x y a b z : c.Quotient}
    (u : c.Quotient) {m r : ℕ} (hx : graphDist c s x (u*a) ≤ m)
    (hy : graphDist c s y (u*b) ≤ m)
    (hz : graphDist c s x z + graphDist c s z y ≤ graphDist c s x y + r) :
    graphDist c s a (u⁻¹*z) + graphDist c s (u⁻¹*z) b ≤ graphDist c s a b + (r+4*m) := by
  rw [← gd_left c s u a (u⁻¹*z),← gd_left c s u (u⁻¹*z) b,
    ← gd_left c s u a b,mul_inv_cancel_left]
  have h₁ := gd_tri c s (u*a) x z
  have h₂ := gd_tri c s z y (u*b)
  have h₃ := gd_tri c s x (u*a) y
  have h₄ := gd_tri c s (u*a) (u*b) y
  rw [gd_symm c s (u*a) x] at h₁
  rw [gd_symm c s (u*b) y] at h₄
  omega

theorem Chart.no_pair (h : Chart G c p W ω k r δ) {u : c.Quotient}
    (hu : u ∉ loops G c ω) {x y : V} {P : Steps I}
    (ha : AtVertex G c ω x a) (hp : Travels G x P y) (hP : FreeGroup.IsReduced P)
    (hk : P.length = k) (hb : b ∈ developed G c ω) (hz : z ∈ developed G c ω)
    (h₁ : graphDist c s a (u*b) ≤ k/100000)
    (h₂ : graphDist c s (a*advance c ω P) (u*z) ≤ k/100000) : False := by
  obtain ⟨v,w,Q,hv,hq,hQ,he⟩ := join_developed hb hz
  have hl := (h.bounds 1 hq hQ).2
  have hh : advance c ω Q = b⁻¹*z := eq_inv_mul_iff_mul_eq.mpr he
  rw [hh,gd_diff,← gd_left c s u b z] at hl
  have h₃ := gd_tri c s (u*b) a (u*z)
  have h₄ := gd_tri c s a (a*advance c ω P) (u*z)
  rw [gd_symm c s (u*b) a] at h₃
  have h₅ := gd_advance c ω P
  rw [← gd_left c s a 1,mul_one] at h₅
  have := h.large
  have hL : Q.length ≤ 80*k := by omega
  have hbad := h.labels.2.1 P (h.covers x y P hp hP (by omega)) hk Q
    (h.covers v w Q hq hQ (by omega)) hL
  apply hbad
  refine ⟨a⁻¹*(u*b),(u*z)⁻¹*(a*advance c ω P),by rw [gd_diff]; exact h₁,
    by rw [gd_diff,gd_symm]; exact h₂,?_,fun hal => hu (aligned_loop ha hp hv hq hal)⟩
  rw [hh]
  group

theorem Chart.overlap (h : Chart G c p W ω k r δ) {u : c.Quotient}
    (hu : u ∉ loops G c ω)
    (ha : a ∈ developed G c ω) (hb : b ∈ developed G c ω)
    {m n : c.Quotient} (hm : m ∈ developed G c ω) (hn : n ∈ developed G c ω)
    (hx : graphDist c s m (u*a) ≤ k/1000000)
    (hy : graphDist c s n (u*b) ≤ k/1000000) : graphDist c s m n ≤ 20*k := by
  by_contra! hh
  obtain ⟨x,y,w,hx',hw,hr,he⟩ := join_developed hm hn
  have hl := gd_advance c ω w
  rw [← gd_left c s m 1,mul_one,he] at hl
  have hk : k ≤ w.length := by omega
  have hd := (h.bounds m hw hr).1 0 k w.length (by omega) hk le_rfl
  rw [trace_start,trace_end,he] at hd
  obtain ⟨z,hz,hz'⟩ := h.projects ha hb (translated_excess c s u hx hy hd)
  rw [← gd_left c s u (u⁻¹ * traceAt c ω m w k) z,mul_inv_cancel_left] at hz'
  have hw' := hw
  rw [← List.take_append_drop k w] at hw'
  obtain ⟨v,hv,_⟩ := travels_cat.mp hw'
  have hr' : FreeGroup.IsReduced (w.take k) :=
    reduced_piece hr ⟨[],w.drop k,by simp⟩
  have ht := h.high
  have hL := h.large
  obtain ⟨_,_,hδ⟩ := h.scale
  refine h.no_pair hu hx' hv hr' (by rw [List.length_take,min_eq_left hk]) ha hz (by omega) ?_
  change graphDist c s (traceAt c ω m w k) (u*z) ≤ _
  omega

theorem Chart.frame [Fintype V] (h : Chart G c p W ω k r δ) (hg : LongCycle G g)
    (hc : ∀ x, ∃ w, Travels G G.root w x)
    (hA : 40*(A*k) ≤ g) (hB : 10*r ≤ k / A^2) :
    Frame c s A k (loops G c ω) (developed G c ω) := by
  refine ⟨⟨1,G.root,root_path _ _ _⟩,finite_orbits G c ω hc,?_,?_,?_⟩
  · intro a ha hn b
    have := h.moves hg ha hn b
    omega
  · intro a ha b hb z hz
    obtain ⟨u,hu,hu'⟩ := h.projects ha hb hz
    obtain ⟨_,_,hδ⟩ := h.scale
    have := h.high
    have hl : 2*(k/A^2) ≤ 2*k/A^2 := by
      by_cases h₀ : A^2 = 0
      · simp [h₀]
      rw [Nat.le_div_iff_mul_le (by omega : 0 < A^2),mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    exact ⟨u,hu,by omega⟩
  · exact fun _ hu _ ha _ hb _ hx _ hy => h.overlap hu ha hb hx hy

end

section

theorem labelledFrom (hG : GraphGoal) : RandomClaim := by
  classical
  intro A hA D
  obtain ⟨d,hd,g₀,hg⟩ := hG D
  refine ⟨max (100*d) (d^(10000*(10^17*A^3))),?_⟩
  intro s hs c p hp _ ht K ε he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hs
  have hm : 4 ≤ s.card := by omega
  obtain ⟨δ,hδ⟩ := gd_hyperbolic hp s
  obtain ⟨T,hT⟩ := budget_at_scale hA (by omega : 1 ≤ d) hm h₂ c p δ he
  obtain ⟨T',hT'⟩ := unit_path_scale δ
  let t := T + T' + K + g₀
  obtain ⟨r,hr,hr₁,hr₂,hr₃⟩ := hT' t (by unfold t; omega)
  have hr' : t ≤ r := by rw [hr,add_mul,one_mul]; omega
  have hb := hT ((δ+1)*t) (by rw [add_mul,one_mul]; unfold t; omega)
  rw [← hr] at hb
  let k := 10^13*A^2*r
  let g := 10^17*A^3*r
  have hk : 10^13*r ≤ k := by
    have h := Nat.mul_le_mul_right r (Nat.mul_le_mul_left (10^13) (Nat.one_le_pow 2 A hA))
    rw [mul_one] at h
    exact h
  have hg' : g = 10000*(A*k) := by unfold g k; ring
  have hAk : k ≤ A*k := Nat.le_mul_of_pos_left _ hA
  have hB : 10*r ≤ k / A^2 := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < A^2)]
    unfold k
    rw [show 10^13*A^2*r = (10^13*r)*A^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨V,I,hV,hI,G,U,W,hW⟩ := hg g (by unfold t at hr'; omega) k (by omega) (by omega)
  have : Nonempty I := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt hW.density)
  obtain ⟨ω,hl,hu⟩ := label_paths hp hδ ht hm (by omega : 0 < k) hb U hW.avoid
    (fun i => by have := hW.few i; omega) W hW.size hW.simple hW.splits
  have hc : Chart G c p W ω k r δ :=
    ⟨hδ,hW.covers,hl,hr₁,by omega,⟨t,hr₂,hr₃⟩⟩
  exact ⟨k,by unfold t at hr'; omega,_,_,_,hc.frame hW.girth hW.connected (by omega) hB,
    hc.barrier,labelling_loss hb hm he hW.size hl,
    fun e _ he' => diagram_pattern hW.connected hW.density hW.conflict hu he'⟩

end

section
open Classical
variable {V I : Type} {G : Diagram V I} {x y z : V} {u v w : Steps I} {g : ℕ}

theorem travel_red (h : FreeGroup.Red u v) (hu : Travels G x u y) : Travels G x v y := by
  unfold FreeGroup.Red at h
  induction h with
  | refl => exact hu
  | tail _ hs ih =>
    cases hs with
    | @not l t i b =>
      obtain ⟨a,hl,ht⟩ := travels_cat.mp ih
      rw [Travels,Travels] at ht
      apply hl.cat
      rw [ht.1,show src G (i,b) = dst G (i,!b) by cases b <;> rfl]
      exact ht.2.2

theorem LongCycle.unique (hg : LongCycle G g) (hu : Travels G x u y) (hv : Travels G x v y)
    (h₁ : FreeGroup.IsReduced u) (h₂ : FreeGroup.IsReduced v) (hl : u.length+v.length < g) :
    u = v := by
  let t := u ++ FreeGroup.invRev v
  have ht : Travels G x (FreeGroup.reduce t) x := travel_red FreeGroup.reduce.red (hu.cat hv.back)
  have he : FreeGroup.reduce t = [] := by
    by_contra hn
    have h := (hg _ _ ht (FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem) hn).trans
      FreeGroup.reduce.red.length_le
    unfold t at h
    rw [List.length_append,FreeGroup.invRev_length] at h
    omega
  have hh : FreeGroup.mk u = FreeGroup.mk v := by
    apply mul_inv_eq_one.mp
    rw [FreeGroup.inv_mk,FreeGroup.mul_mk,← FreeGroup.reduce.self (L := t),he]
    rfl
  have h := FreeGroup.reduce.sound hh
  rwa [h₁.reduce_eq,h₂.reduce_eq] at h

theorem LongCycle.nodup (hg : LongCycle G g) (hw : Travels G x w y)
    (hr : FreeGroup.IsReduced w) (hl : w.length < g) : (w.map Prod.fst).Nodup := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    rw [Travels] at hw
    rw [List.map_cons,List.nodup_cons]
    rw [List.length_cons] at hl
    refine ⟨?_,ih hw.2 (List.IsChain.tail hr) (by omega)⟩
    intro h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp h
    obtain ⟨l,t,rfl⟩ := List.mem_iff_append.mp hb
    obtain ⟨z,hz,ht⟩ := travels_cat.mp hw.2
    rw [Travels] at ht
    rw [ht.1] at hz
    rw [List.length_append,List.length_cons] at hl
    by_cases hh : a.2 = b.2
    · have he' : b = a := Prod.ext he hh.symm
      subst b
      have hh' : Travels G (src G a) (a::l) (src G a) := ⟨rfl,hz⟩
      have rr := reduced_piece hr (show List.IsInfix (a::l) (a::(l++a::t)) from ⟨[],a::t,rfl⟩)
      have := hg _ _ hh' rr (by simp)
      rw [List.length_cons] at this
      omega
    · have he' : src G b = dst G a := by
        unfold src dst
        cases h₁ : a.2 <;> cases h₂ : b.2 <;> simp_all only [Bool.true_eq_false,
          Bool.false_eq_true,if_false,if_true,not_true_eq_false]
      rw [he'] at hz
      have rr := reduced_piece hr (show List.IsInfix l (a::(l++b::t)) from ⟨[a],b::t,rfl⟩)
      have hn : l ≠ [] := by
        rintro rfl
        exact hh ((FreeGroup.isReduced_cons_cons.mp hr).1 he.symm)
      have := hg _ _ hz rr hn
      omega

def Hits (G : Diagram V I) (x : V) (w : Steps I) (y a : V) : Prop :=
  ∃ l t, w = l++t ∧ Travels G x l a ∧ Travels G a t y

theorem hits_left (hw : Travels G x w y) {i : I} (hi : i ∈ w.map Prod.fst) :
    Hits G x w y (G.left i) := by
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨l,t,rfl⟩ := List.mem_iff_append.mp ha
  obtain ⟨z,hl,ht⟩ := travels_cat.mp hw
  rw [Travels] at ht
  obtain ⟨rfl,ht⟩ := ht
  cases b with
  | true => exact ⟨l,(a,true)::t,rfl,hl,⟨rfl,ht⟩⟩
  | false => exact ⟨l++[(a,false)],t,by simp,hl.cat (show Travels G _ [(a,false)] _ from
      ⟨rfl,rfl⟩),ht⟩

end

section
open Classical
variable {V I : Type} {G : Diagram V I} {x y z a b : V} {u v w l t P Q : Steps I} {g k : ℕ}

theorem between_hits (ha : Hits G x w y a) (hb : Hits G x w y b) :
    ∃ v, List.IsInfix v w ∧ (Travels G a v b ∨ Travels G b v a) := by
  obtain ⟨l,t,rfl,hl,ht⟩ := ha
  obtain ⟨m,r,he,hm,hr⟩ := hb
  rcases List.append_eq_append_iff.mp he with (⟨v,rfl,rfl⟩|⟨v,rfl,rfl⟩)
  · obtain ⟨z,h₁,h₂⟩ := travels_cat.mp hm
    rw [hl.unique h₁]
    exact ⟨v,⟨l,r,by simp⟩,Or.inl h₂⟩
  · obtain ⟨z,h₁,h₂⟩ := travels_cat.mp hl
    rw [hm.unique h₁]
    exact ⟨v,⟨m,t,rfl⟩,Or.inr h₂⟩

theorem shared_middle (hg : LongCycle G g) (hu : Travels G a u b) (hr : FreeGroup.IsReduced u)
    (ha : Hits G x Q y a) (hb : Hits G x Q y b) (hQ : FreeGroup.IsReduced Q)
    (hl : u.length+Q.length < g) :
    ∃ b : Bool, List.IsInfix (middlePart (some b) u) Q := by
  obtain ⟨v,hv,h⟩ := between_hits ha hb
  have hv' := reduced_piece hQ hv
  have hlen : u.length + v.length < g := by
    have := hv.length_le
    omega
  rcases h with h|h
  · have he := hg.unique hu h hr hv' hlen
    exact ⟨true,by rw [he]; exact hv⟩
  · have hi : FreeGroup.IsReduced (FreeGroup.invRev u) := by
      rw [FreeGroup.isReduced_iff_reduce_eq,FreeGroup.reduce_invRev,hr.reduce_eq]
    have he := hg.unique hu.back h hi hv' (by rw [FreeGroup.invRev_length]; exact hlen)
    exact ⟨false,by rw [middlePart,he]; exact hv⟩

theorem private_middle (h : ((l++u++t).map Prod.fst).Nodup) :
    (u.map Prod.fst).Nodup ∧
      ∀ i ∈ u.map Prod.fst, i ∉ l.map Prod.fst ∧ i ∉ t.map Prod.fst := by
  rw [List.map_append,List.map_append,List.nodup_append',List.nodup_append'] at h
  refine ⟨h.1.2.1,fun i hi => ⟨fun hi' => h.1.2.2 hi' hi,?_⟩⟩
  exact fun hi' => h.2.2 (List.mem_append.mpr (Or.inr hi)) hi'

theorem split_private (hn : (P.map Prod.fst).Nodup) (he : P = l++u++t)
    (hl : P.length ≤ 4*u.length) (hp : ∀ i ∈ u.map Prod.fst, i ∉ Q.map Prod.fst) :
    PairSplit P Q := by
  subst P
  obtain ⟨hm,h⟩ := private_middle hn
  refine ⟨l,u,t,[],Q,none,rfl,rfl,hl,hm,fun i hi => ?_⟩
  exact ⟨(h i hi).1,(h i hi).2,by simp,hp i hi⟩

theorem split_shared (hn : (P.map Prod.fst).Nodup) (hn' : (Q.map Prod.fst).Nodup)
    (he : P = l++u++t) (hl : P.length ≤ 4*u.length)
    (hh : ∃ b : Bool, List.IsInfix (middlePart (some b) u) Q) : PairSplit P Q := by
  obtain ⟨b,m,r,rfl⟩ := hh
  subst P
  obtain ⟨hm,h⟩ := private_middle hn
  have h' := (private_middle hn').2
  refine ⟨l,u,t,m,r,some b,rfl,rfl,hl,hm,fun i hi => ?_⟩
  have hi' : i ∈ (middlePart (some b) u).map Prod.fst := by
    cases b
    · simpa [middlePart,FreeGroup.invRev,List.map_reverse,Function.comp_def] using hi
    · exact hi
  exact ⟨(h i hi).1,(h i hi).2,h' i hi'⟩

theorem split_three (hg : LongCycle G g)
    (hp : Travels G x (l++u++t) y) (hP : FreeGroup.IsReduced (l++u++t))
    (hq : Travels G a Q b) (hQ : FreeGroup.IsReduced Q)
    (hl : (l++u++t).length + Q.length < g)
    (hl₁ : (l++u++t).length ≤ 4*l.length) (hl₂ : (l++u++t).length ≤ 4*u.length)
    (hl₃ : (l++u++t).length ≤ 4*t.length) :
    PairSplit (l++u++t) Q := by
  have hn := hg.nodup hp hP (by omega)
  have hn' := hg.nodup hq hQ (by omega)
  by_cases h₁ : ∀ i ∈ l.map Prod.fst, i ∉ Q.map Prod.fst
  · exact split_private (l := []) (t := u++t) hn (by simp) hl₁ h₁
  by_cases h₂ : ∀ i ∈ t.map Prod.fst, i ∉ Q.map Prod.fst
  · exact split_private (l := l++u) (t := []) hn (by simp) hl₃ h₂
  push Not at h₁ h₂
  obtain ⟨i,hi,hi'⟩ := h₁
  obtain ⟨j,hj,hj'⟩ := h₂
  obtain ⟨v,hv,ht⟩ := travels_cat.mp hp
  obtain ⟨w,hw,hu⟩ := travels_cat.mp hv
  obtain ⟨l₁,l₂,rfl,_,ha⟩ := hits_left hw hi
  obtain ⟨t₁,t₂,rfl,hb,_⟩ := hits_left ht hj
  have he : l₁++l₂++u++(t₁++t₂) = l₁++(l₂++u++t₁)++t₂ := by simp
  apply split_shared hn hn' he
  · simp only [List.length_append] at hl₂ ⊢
    omega
  · apply shared_middle hg ((ha.cat hu).cat hb) (reduced_piece hP ⟨l₁,t₂,he.symm⟩)
      (hits_left hq hi') (hits_left hq hj') hQ
    simp only [List.length_append] at hl ⊢
    omega

theorem split_paths (hg : LongCycle G g)
    (hp : Travels G x P y) (hP : FreeGroup.IsReduced P)
    (hq : Travels G a Q b) (hQ : FreeGroup.IsReduced Q)
    (hl : P.length+Q.length < g) (hk : 6 ≤ P.length) : PairSplit P Q := by
  let n := P.length/3
  let l := P.take n
  let u := (P.drop n).take n
  let t := (P.drop n).drop n
  have he : l++u++t = P := by
    unfold l u t
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have h₁ : P.length ≤ 4*l.length := by unfold l n; rw [List.length_take]; omega
  have h₂ : P.length ≤ 4*u.length := by unfold u n; rw [List.length_take,List.length_drop]; omega
  have h₃ : P.length ≤ 4*t.length := by unfold t n; rw [List.length_drop,List.length_drop]; omega
  rw [← he]
  refine split_three (x := x) (y := y) hg ?_ ?_ hq hQ ?_ ?_ ?_ ?_ <;> rw [he] <;> assumption

end

noncomputable section
open Classical
variable {m g N : ℕ}

def codePt (a : Fin m × Bool) : ℤ := 6*(a.1.val : ℤ) + if a.2 then 3 else 0

theorem code_gap {a b : Fin m × Bool} (h : a.1 = b.1 → a.2 = b.2) :
    3 ≤ |codePt b-codePt (a.1,!a.2)| ∧ |codePt b-codePt (a.1,!a.2)| ≤ 6*(m : ℤ) := by
  rcases a with ⟨a,u⟩
  rcases b with ⟨b,v⟩
  change (a = b → u = v) at h
  cases u <;> cases v <;> simp [codePt,abs_eq_max_neg] at * <;> omega

def swing (R : Type) [CommRing R] (a : Fin m × Bool) (p : R × R) : R × R :=
  let y := p.1 - (codePt (a.1,!a.2) : R) * p.2
  ((codePt a : R) * y + p.2,y)

theorem swing_back (R : Type) [CommRing R] (a : Fin m × Bool) (p : R × R) :
    swing R (a.1,!a.2) (swing R a p) = p := by
  rcases a with ⟨i,b⟩
  rcases p with ⟨x,y⟩
  simp only [swing,Bool.not_not]
  congr 1 <;> ring

def swingPerm (R : Type) [CommRing R] (a : Fin m × Bool) : Equiv.Perm (R × R) where
  toFun := swing R a
  invFun := swing R (a.1,!a.2)
  left_inv := swing_back R a
  right_inv := by
    intro p
    simpa only [Bool.not_not,Prod.mk.eta] using swing_back R (a.1,!a.2) p

def spins (R : Type) [CommRing R] (w : Steps (Fin m)) : Equiv.Perm (R × R) :=
  (w.map (swingPerm R)).prod

theorem spins_cons (R : Type) [CommRing R] (a : Fin m × Bool) (w : Steps (Fin m))
    (p : R × R) : spins R (a::w) p = swing R a (spins R w p) := rfl

theorem spins_bounds (a : Fin m × Bool) (w : Steps (Fin m)) (hr : FreeGroup.IsReduced (a::w)) :
    let p := spins ℤ (a::w) (1,0)
    1 ≤ |p.2| ∧ |p.2| ≤ (16*(m : ℤ)+1)^(a::w).length ∧
      |p.1-codePt a*p.2| ≤ |p.2| := by
  induction w generalizing a with
  | nil =>
    rw [spins_cons]
    change 1 ≤ |(swing ℤ a (1,0)).2| ∧ _ ≤ _ ∧ _ ≤ _
    simp [swing,spins]
  | cons b w ih =>
    obtain ⟨hh,ht⟩ := FreeGroup.isReduced_cons_cons.mp hr
    obtain ⟨ha,hb⟩ := code_gap (a := a) (b := b) hh
    obtain ⟨h₁,h₂,h₃⟩ := ih b ht
    let p := spins ℤ (b::w) (1,0)
    let q := swing ℤ a p
    change 1 ≤ |p.2| at h₁
    change |p.2| ≤ _ at h₂
    change |p.1-codePt b*p.2| ≤ |p.2| at h₃
    have e : q.2 = (codePt b-codePt (a.1,!a.2))*p.2+(p.1-codePt b*p.2) := by
      simp only [q,swing,Int.cast_id]
      ring
    have hl : |p.2| ≤ |q.2| := by
      have H := mul_le_mul_of_nonneg_right ha (abs_nonneg p.2)
      rw [← abs_mul] at H
      have e' : (codePt b-codePt (a.1,!a.2))*p.2 = q.2 + -(p.1-codePt b*p.2) := by
        rw [e]; ring
      rw [e'] at H
      have H' := abs_add_le q.2 (-(p.1-codePt b*p.2))
      rw [abs_neg] at H'
      omega
    refine ⟨h₁.trans hl,?_,?_⟩
    · change |q.2| ≤ (16*(m : ℤ)+1)^((b::w).length+1)
      rw [e,pow_succ']
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have H := mul_le_mul_of_nonneg_right hb (abs_nonneg p.2)
      have H' := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 16*(m : ℤ)+1)
      nlinarith [mul_nonneg (Int.natCast_nonneg m) (abs_nonneg p.2)]
    · change |q.1-codePt a*q.2| ≤ |q.2|
      have hq : q.1-codePt a*q.2 = p.2 := by simp [q,swing]
      rwa [hq]

theorem spins_cast (N : ℕ) (w : Steps (Fin m)) :
    let p := spins ℤ w (1,0)
    spins (ZMod N) w (1,0) = ((p.1 : ZMod N),(p.2 : ZMod N)) := by
  induction w with
  | nil =>
    change ((1,0) : ZMod N × ZMod N) = ((↑(1 : ℤ) : ZMod N),(↑(0 : ℤ) : ZMod N))
    simp
  | cons a w ih =>
    dsimp only at ih ⊢
    rw [spins_cons,spins_cons,ih]
    simp [swing,spins]

theorem spins_free (hm : 1 ≤ m) (w : Steps (Fin m)) (hr : FreeGroup.IsReduced w)
    (hne : w ≠ []) (hl : w.length < g) :
    spins (ZMod ((16*m+1)^g)) w ≠ 1 := by
  cases w with
  | nil => contradiction
  | cons a w =>
    let p := spins ℤ (a::w) (1,0)
    obtain ⟨h₁,h₂,_⟩ := spins_bounds a w hr
    change 1 ≤ |p.2| at h₁
    change |p.2| ≤ _ at h₂
    intro he
    have hh := spins_cast ((16*m+1)^g) (a::w)
    rw [he] at hh
    have hz : (p.2 : ZMod ((16*m+1)^g)) = 0 := (congrArg Prod.snd hh).symm
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    rw [Int.abs_eq_natAbs] at h₁
    have hle := Nat.le_of_dvd (show 0 < p.2.natAbs by omega)
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
    have hlt : (16*(m : ℤ)+1)^(a::w).length < (16*(m : ℤ)+1)^g :=
      pow_lt_pow_right₀ (by omega) hl
    have hn : (↑((16*m+1)^g : ℕ) : ℤ) ≤ |p.2| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hle
    push_cast at hn
    omega

end

noncomputable section
open Classical
variable {m g N : ℕ} {V : Type} [Group V]

def generator (σ : Fin m → V) (a : Fin m × Bool) : V :=
  if a.2 then σ a.1 else (σ a.1)⁻¹

def spell (σ : Fin m → V) (w : Steps (Fin m)) := (w.map (generator σ)).prod

theorem spell_cons (σ : Fin m → V) (a : Fin m × Bool) (w : Steps (Fin m)) :
    spell σ (a::w) = generator σ a * spell σ w := rfl

def ShortFree (σ : Fin m → V) (g : ℕ) : Prop :=
  ∀ w : Steps (Fin m), FreeGroup.IsReduced w → w ≠ [] → w.length < g → spell σ w ≠ 1

theorem spins_cat (N : ℕ) (u v : Steps (Fin m)) :
    spins (ZMod N) (u++v) = spins (ZMod N) u * spins (ZMod N) v := by
  simp only [spins,List.map_append,List.prod_append]

theorem spins_rev (N : ℕ) (w : Steps (Fin m)) :
    spins (ZMod N) (FreeGroup.invRev w) = (spins (ZMod N) w)⁻¹ := by
  induction w with
  | nil => exact inv_one.symm
  | cons a w ih =>
    rw [FreeGroup.invRev_cons,spins_cat,ih]
    change _ * _ = (swingPerm (ZMod N) a * spins (ZMod N) w)⁻¹
    rw [mul_inv_rev]
    congr 1
    rw [Equiv.Perm.ext_iff]
    intro x
    change (swingPerm (ZMod N) (a.1,!a.2) * 1) x = _
    rw [mul_one]
    rfl

def spinGroup (m N : ℕ) : Subgroup (Equiv.Perm (ZMod N × ZMod N)) where
  carrier := {x | ∃ w : Steps (Fin m), spins (ZMod N) w = x}
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_,spins_cat N u v⟩
  inv_mem' := by
    rintro _ ⟨w,rfl⟩
    exact ⟨_,spins_rev N w⟩

def spinGen (m N : ℕ) (i : Fin m) : spinGroup m N :=
  ⟨swingPerm (ZMod N) (i,true),[(i,true)],mul_one _⟩

theorem spell_coe (N : ℕ) (w : Steps (Fin m)) :
    (spell (spinGen m N) w).val = spins (ZMod N) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [spell_cons]
    change (generator (spinGen m N) a).val * (spell (spinGen m N) w).val = swingPerm (ZMod N) a * spins (ZMod N) w
    rw [ih]
    congr 1
    rw [Equiv.Perm.ext_iff]
    intro x
    rcases a with ⟨i,b⟩
    cases b <;> rfl

theorem spins_linear (N : ℕ) (w : Steps (Fin m)) (x : ZMod N × ZMod N) :
    let f := spins (ZMod N) w
    f x = (x.1 * (f (1,0)).1 + x.2 * (f (0,1)).1,
      x.1 * (f (1,0)).2 + x.2 * (f (0,1)).2) := by
  induction w with
  | nil =>
    change x = (x.1*1+x.2*0,x.1*0+x.2*1)
    simp
  | cons a w ih =>
    dsimp only at ih ⊢
    simp only [spins_cons,ih,swing]
    congr 1 <;> ring

theorem spin_card (m N : ℕ) [NeZero N] [Fintype (spinGroup m N)] :
    Fintype.card (spinGroup m N) ≤ N^4 := by
  let f (v : spinGroup m N) := (v.val (1,0),v.val (0,1))
  have hi : Function.Injective f := by
    intro v u he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    obtain ⟨w,hw⟩ := v.property
    obtain ⟨t,ht⟩ := u.property
    apply Subtype.ext
    rw [Equiv.Perm.ext_iff]
    intro x
    have hv := spins_linear N w x
    have hu := spins_linear N t x
    dsimp only at hv hu
    rw [hw,h₁,h₂] at hv
    rw [ht] at hu
    exact hv.trans hu.symm
  refine (Fintype.card_le_of_injective f hi).trans ?_
  simp only [Fintype.card_prod,ZMod.card]
  exact le_of_eq (by ring)

theorem finite_free (m g : ℕ) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Group V) (_ : Fintype V) (σ : Fin m → V),
      (∀ v : V, ∃ w : Steps (Fin m), spell σ w = v) ∧ ShortFree σ g ∧
        Fintype.card V ≤ ((16*m+1)^g)^4 := by
  let N := (16*m+1)^g
  have : NeZero N := ⟨by unfold N; positivity⟩
  let _ := Fintype.ofFinite (spinGroup m N)
  refine ⟨spinGroup m N,inferInstance,inferInstance,spinGen m N,?_,?_,spin_card _ _⟩
  · intro v
    obtain ⟨w,hw⟩ := v.property
    exact ⟨w,Subtype.ext ((spell_coe N w).trans hw)⟩
  · intro w hr hn hl he
    apply spins_free hm w hr hn hl
    rw [← spell_coe,he]
    rfl

end

noncomputable section
open Classical
variable {m g : ℕ} {V : Type} [Group V] {σ : Fin m → V} {x y : V}
  {w : Steps (V × Fin m)}

def network (σ : Fin m → V) : Diagram V (V × Fin m) where
  root := 1
  left := Prod.fst
  right := fun i => i.1 * σ i.2

def edgeAt (σ : Fin m → V) (x : V) (a : Fin m × Bool) : (V × Fin m) × Bool :=
  if a.2 then ((x,a.1),true) else ((x*(σ a.1)⁻¹,a.1),false)

def color (a : (V × Fin m) × Bool) := (a.1.2,a.2)

theorem edgeAt_src (σ : Fin m → V) (x : V) (a : Fin m × Bool) :
    src (network σ) (edgeAt σ x a) = x := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [edgeAt,src,network]

theorem edgeAt_dst (σ : Fin m → V) (x : V) (a : Fin m × Bool) :
    dst (network σ) (edgeAt σ x a) = x * generator σ a := by
  rcases a with ⟨i,b⟩
  cases b <;> rfl

theorem edgeAt_color (σ : Fin m → V) (a : (V × Fin m) × Bool) :
    edgeAt σ (src (network σ) a) (color a) = a := by
  rcases a with ⟨⟨x,i⟩,b⟩
  cases b <;> simp [edgeAt,src,network,color]

def thread (σ : Fin m → V) : V → Steps (Fin m) → Steps (V × Fin m)
  | _,[] => []
  | x,a::w => edgeAt σ x a :: thread σ (x * generator σ a) w

theorem thread_length (σ : Fin m → V) (x : V) (u : Steps (Fin m)) :
    (thread σ x u).length = u.length := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => simp only [thread,List.length_cons,ih]

theorem thread_walk (σ : Fin m → V) (x : V) (u : Steps (Fin m)) :
    Travels (network σ) x (thread σ x u) (x * spell σ u) := by
  induction u generalizing x with
  | nil => exact (mul_one x).symm
  | cons a u ih =>
    rw [thread,Travels,edgeAt_src,edgeAt_dst,spell_cons,← mul_assoc]
    exact ⟨rfl,ih _⟩

theorem read_thread (hw : Travels (network σ) x w y) : thread σ x (w.map color) = w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [Travels] at hw
    have hh := edgeAt_dst σ x (color a)
    rw [hw.1,edgeAt_color] at hh
    rw [List.map_cons,thread,hw.1,edgeAt_color,← hh,ih hw.2]

theorem color_adj {a b : (V × Fin m) × Bool} (h : dst (network σ) a = src (network σ) b)
    (hh : a.1 = b.1 → a.2 = b.2) (he : (color a).1 = (color b).1) :
    (color a).2 = (color b).2 := by
  rcases a with ⟨⟨x,i⟩,c⟩
  rcases b with ⟨⟨y,j⟩,d⟩
  change i = j at he
  subst j
  cases c <;> cases d
  · rfl
  · exact hh (Prod.ext h rfl)
  · exact hh (Prod.ext (mul_right_cancel (show x*σ i = y*σ i from h)) rfl)
  · rfl

theorem color_reduced (hw : Travels (network σ) x w y) (hr : FreeGroup.IsReduced w) :
    FreeGroup.IsReduced (w.map color) := by
  induction w generalizing x with
  | nil => exact FreeGroup.IsReduced.nil
  | cons a w ih =>
    cases w with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons b w =>
      rw [Travels] at hw
      obtain ⟨h₁,h₂⟩ := FreeGroup.isReduced_cons_cons.mp hr
      exact FreeGroup.isReduced_cons_cons.mpr
        ⟨color_adj (show dst (network σ) a = src (network σ) b from hw.2.1) h₁,ih hw.2 h₂⟩

theorem network_girth (hs : ShortFree σ g) : LongCycle (network σ) g := by
  intro x w hw hr hn
  by_contra! hl
  have hh := thread_walk σ x (w.map color)
  rw [read_thread hw] at hh
  have he := hw.unique hh
  apply hs _ (color_reduced hw hr) (by simpa) (by simpa)
  exact mul_left_cancel (show x*spell σ (w.map color) = x*1 by rw [mul_one]; exact he.symm)

theorem network_connected (hs : ∀ v, ∃ w, spell σ w = v) :
    ∀ x, ∃ w, Travels (network σ) (network σ).root w x := by
  intro x
  obtain ⟨w,rfl⟩ := hs x
  have hh := thread_walk σ 1 w
  rw [one_mul] at hh
  exact ⟨_,hh⟩

def conflicts (σ : Fin m → V) (i : V × Fin m) : Finset (V × Fin m) :=
  ((Finset.univ.image fun j => (i.1,j)) ∪
    (Finset.univ.image fun j => (i.1 * σ i.2 * (σ j)⁻¹,j))).erase i

theorem conflict_card (σ : Fin m → V) (i : V × Fin m) :
    (conflicts σ i).card ≤ 2*m := by
  unfold conflicts
  refine Finset.card_erase_le.trans ((Finset.card_union_le _ _).trans ?_)
  rw [two_mul]
  apply Nat.add_le_add <;> exact Finset.card_image_le.trans (by simp)

theorem conflict_mem (σ : Fin m → V) (i j : V × Fin m) (hn : i ≠ j)
    (he : (network σ).left i = (network σ).left j ∨ (network σ).right i = (network σ).right j) :
    j ∈ conflicts σ i := by
  refine Finset.mem_erase.mpr ⟨hn.symm,Finset.mem_union.mpr ?_⟩
  rcases he with h|h
  · exact Or.inl (Finset.mem_image.mpr ⟨j.2,Finset.mem_univ _,Prod.ext h rfl⟩)
  · change i.1*σ i.2 = j.1*σ j.2 at h
    exact Or.inr (Finset.mem_image.mpr ⟨j.2,Finset.mem_univ _,
      Prod.ext (by rw [h,mul_inv_cancel_right]) rfl⟩)

end

noncomputable section
open Classical
variable {m g k n : ℕ} {V : Type} [Group V] [Fintype V] {σ : Fin m → V}

def colorWords (m : ℕ) : ℕ → Finset (Steps (Fin m))
  | 0 => {[]}
  | n+1 => insert [] (((Finset.univ : Finset (Fin m × Bool)) ×ˢ colorWords m n).image
      (fun p => p.1::p.2))

theorem mem_colors {w : Steps (Fin m)} : w ∈ colorWords m n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [colorWords]
  | succ n ih =>
    rw [colorWords,Finset.mem_insert,Finset.mem_image]
    constructor
    · rintro (rfl|⟨⟨a,u⟩,hu,rfl⟩)
      · simp
      exact Nat.succ_le_succ (ih.mp (Finset.mem_product.mp hu).2)
    · intro h
      cases w with
      | nil => exact Or.inl rfl
      | cons a w =>
        exact Or.inr ⟨(a,w),Finset.mem_product.mpr
          ⟨Finset.mem_univ _,ih.mpr (Nat.le_of_succ_le_succ h)⟩,rfl⟩

theorem colors_card (m n : ℕ) : (colorWords m n).card ≤ (2*m+1)^n := by
  induction n with
  | zero => simp [colorWords]
  | succ n ih =>
    rw [colorWords,pow_succ']
    refine (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right
      Finset.card_image_le 1).trans ?_)
    rw [Finset.card_product,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,Nat.mul_comm m 2,add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

def allPaths (σ : Fin m → V) (k : ℕ) : Finset (Steps (V × Fin m)) :=
  ((Finset.univ ×ˢ colorWords m (100*k)).image
    (fun p : V × Steps (Fin m) => thread σ p.1 p.2)).filter FreeGroup.IsReduced

theorem all_covers (σ : Fin m → V) (k : ℕ) : ShortWalk (network σ) k (allPaths σ k) := by
  intro x y w hw hr hl
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x,w.map color),Finset.mem_product.mpr
    ⟨Finset.mem_univ _,mem_colors.mpr (by simpa only [List.length_map] using hl)⟩,read_thread hw⟩,hr⟩

theorem all_spec {w : Steps (V × Fin m)} (hw : w ∈ allPaths σ k) :
    ∃ x y, Travels (network σ) x w y ∧ FreeGroup.IsReduced w ∧ w.length ≤ 100*k := by
  obtain ⟨hw,hr⟩ := Finset.mem_filter.mp hw
  obtain ⟨⟨x,t⟩,ht,rfl⟩ := Finset.mem_image.mp hw
  exact ⟨_,_,thread_walk σ x t,hr,(thread_length σ x t).le.trans
    (mem_colors.mp (Finset.mem_product.mp ht).2)⟩

theorem all_card (σ : Fin m → V) (hk : 300*k ≤ g)
    (hv : Fintype.card V ≤ ((16*m+1)^g)^4) :
    (allPaths σ k).card ≤ ((16*m+1)^2)^(4*g) := by
  unfold allPaths
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product,Finset.card_univ]
  refine (Nat.mul_le_mul hv ((colors_card m (100*k)).trans
    (Nat.pow_le_pow_left (show 2*m+1 ≤ 16*m+1 by omega) _))).trans ?_
  rw [← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem build_diagram : GraphGoal := by
  intro D
  let m := 4*D+2
  have hm : 2 ≤ m := by unfold m; omega
  let d := (16*m+1)^2
  have hd : m ≤ d := (show m ≤ 16*m+1 by omega).trans (Nat.le_self_pow (by decide) _)
  refine ⟨d,by omega,1,?_⟩
  intro g hg k hk hkg
  obtain ⟨V,hV,hF,σ,hs,hg',hv⟩ := finite_free m g (by omega)
  have h := network_girth hg'
  refine ⟨V,V × Fin m,hF,inferInstance,network σ,conflicts σ,allPaths σ k,
    ⟨?_,network_connected hs,h,all_covers σ k,all_card σ hkg hv,?_,?_,?_,?_,conflict_mem σ⟩⟩
  · rw [Fintype.card_prod,Fintype.card_fin,mul_comm (4*D)]
    exact Nat.mul_lt_mul_of_pos_left (by unfold m; omega) Fintype.card_pos
  · intro w hw
    obtain ⟨x,y,ht,hr,hl⟩ := all_spec hw
    exact h.nodup ht hr (by omega)
  · intro w hw hw' v hv hv'
    obtain ⟨x,y,ht,hr,hl⟩ := all_spec hw
    obtain ⟨a,b,ht',hr',hl'⟩ := all_spec hv
    exact split_paths h ht hr ht' hr' (by omega) (by omega)
  · intro i
    exact Finset.notMem_erase _ _
  · intro i
    exact (conflict_card σ i).trans (Nat.mul_le_mul_left _ hd)

end

theorem good_chunk {B : Finset Word} {w v : Word} {s : Labels}
    (h : Good s B w) (hv : List.IsInfix v w) : Good s B v := by
  refine ⟨?_, ?_, fun u hu hh => h.2.2 u hu (hh.trans hv)⟩
  · intro a ha
    obtain ⟨l,r,rfl⟩ := hv
    exact h.1 a (by simp [ha])
  · obtain ⟨l,r,rfl⟩ := hv
    have hh := h.2.1
    unfold FreeGroup.IsReduced at hh ⊢
    simp only [List.isChain_append] at hh
    tauto

section
variable {X : Type} {d D : X → X → ℕ} {n s δ L J : ℕ}

def Window (δ J : ℕ) : Prop :=
  ∃ t : ℕ, 2*J ≤ 2^t ∧ 32*(detourCost 2 δ t 1+2*δ+1) < J

theorem window_exists (δ : ℕ) : ∃ J, Window δ J := by
  let C := 100000*(δ+1)
  let t := 4+2*C
  have ht : 4 ≤ t := by unfold t; omega
  refine ⟨C*t,t,?_,?_⟩
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (show 2*C ≤ t by unfold t; omega)).trans (quadratic_exp ht)
  · have h : 4*δ ≤ t*δ := Nat.mul_le_mul_right _ ht
    unfold detourCost C
    rw [mul_assoc 100000,add_mul δ 1 t,one_mul,Nat.mul_comm δ t]
    omega

theorem window_bound {f : ℕ → X} (h : NatFour D δ) (hw : Window δ J)
    (hs : StepBound D f n 2) (hl : LocalLower D f n J 1) : n ≤ 40*D (f 0) (f n)+1 := by
  obtain ⟨t,ht,hJ⟩ := hw
  have hd := all_detours h hl (B := detourCost 2 δ t 1)
    (fun _ _ _ => local_detour h hs hl ht) (by omega)
  simpa only [Nat.sub_zero] using global_lower hl hd hJ (Nat.zero_le n) le_rfl

def SparseControl (d D : X → X → ℕ) (s L : ℕ) (a b : X) : Prop :=
  ∀ x y, d x y ≤ s*L →
    d a y + d b x ≤ d a x + d b y + 4*(s*D x y)

theorem sample_interval (hs : 0 < s) {i j : ℕ} (h : i ≤ j) (hj : j ≤ n/s+1) :
    min (s*i) n ≤ min (s*j) n ∧
    min (s*j) n - min (s*i) n ≤ s*(j-i) ∧
    s*(j-i) ≤ min (s*j) n - min (s*i) n + s := by
  have h₁ := Nat.mul_le_mul_left s h
  have h₂ := Nat.mul_le_mul_left s hj
  rw [Nat.mul_succ] at h₂
  have h₃ := Nat.div_add_mod n s
  rw [Nat.mul_sub]
  omega

theorem sparse_bounds {a b : X} (hd : Segments d) (hy : ∀ x y, d x y = d y x)
    (hD : NatFour D δ) (hw : Window δ J) (hs : 0 < s)
    (hu : ∀ x y, s * D x y ≤ d x y + s)
    (hf : SparseControl d D s (2*J) a b) : d a b ≤ s*(40*D a b+1) := by
  obtain ⟨f,h₁,h₂,hg⟩ := hd a b
  let n := d a b
  let m := n/s+1
  let t (i : ℕ) := min (s*i) n
  let g (i : ℕ) := f (t i)
  have h₃ : n ≤ s*m := by
    have := Nat.div_add_mod n s
    have := Nat.mod_lt n hs
    unfold m
    rw [Nat.mul_succ]
    omega
  have h₄ (i : ℕ) : t i ≤ n := min_le_right _ _
  have h₅ (i j : ℕ) (hi : i ≤ j) (hj : j ≤ m) :
      d (g i) (g j) ≤ s*(j-i) ∧ s*(j-i) ≤ d (g i) (g j) + s := by
    obtain ⟨ht,hl,hr⟩ := sample_interval hs hi hj
    have he : d (g i) (g j) = t j - t i := hg _ _ ht (h₄ j)
    rw [he]
    exact ⟨hl,hr⟩
  have ha (i : ℕ) : d a (g i) = t i := by
    have he := hg 0 (t i) (by omega) (h₄ i)
    rwa [h₁,Nat.sub_zero] at he
  have hb (i : ℕ) : d b (g i) = n-t i := by
    rw [hy]
    have he := hg (t i) n (h₄ i) le_rfl
    change d (f (t i)) (f (d a b)) = _ at he
    rw [h₂] at he
    exact he
  have hstep : StepBound D g m 2 := by
    intro i j hi hj
    by_cases he : i = j
    · subst i; rw [hD.self]; omega
    have ht := (hu _ _).trans (Nat.add_le_add_right (h₅ i j hi hj).1 s)
    apply Nat.le_of_mul_le_mul_left _ hs
    have hm := Nat.mul_le_mul_left s (show j-i+1 ≤ 2*(j-i) by omega)
    rw [Nat.mul_succ] at hm
    exact ht.trans hm
  have hlow : LocalLower D g m J 1 := by
    intro i j hi hj hl
    obtain ⟨ht,hu'⟩ := h₅ i j hi hj
    have he := hf (g i) (g j) (ht.trans (Nat.mul_le_mul_left s hl))
    rw [ha,hb,ha,hb] at he
    have hd' : d (g i) (g j) = t j - t i :=
      hg _ _ (sample_interval hs hi hj).1 (h₄ j)
    have h₆ := h₄ i
    have h₇ := h₄ j
    apply Nat.le_of_mul_le_mul_left _ hs
    rw [Nat.mul_succ,mul_left_comm s 16]
    omega
  have hh := window_bound hD hw hstep hlow
  have h₆ : g 0 = a := by simpa [g,t] using h₁
  have h₇ : g m = b := by unfold g t; rw [min_eq_right h₃]; exact h₂
  rw [h₆,h₇] at hh
  exact h₃.trans (Nat.mul_le_mul_left s hh)

end

noncomputable section
variable {c : Con Base} {s : Labels} {Y : Set c.Quotient} {H : Subgroup c.Quotient}
  {δ k A : ℕ} {a b x y : c.Quotient}

def ClearSide (c : Con Base) (s : Labels) (Y : Set c.Quotient) (δ k : ℕ)
    (a : c.Quotient) : Prop :=
  let d := graphDist c s
  ∀ g x y, d a x + d x 1 ≤ d a 1 + δ → d a y + d y 1 ≤ d a 1 + δ →
    d x y = 3*k/2 → (∃ u ∈ Y, d x (g*u) ≤ k/10000000) →
    (∃ v ∈ Y, d y (g*v) ≤ k/10000000) → False

def Oscillation (c : Con Base) (s : Labels) (Y : Set c.Quotient) (k : ℕ)
    (a b : c.Quotient) : Prop :=
  let d := graphDist c s
  ∀ g, ∀ u ∈ Y, ∀ v ∈ Y, d a (g*u) + d b (g*v) ≤ d a (g*v) + d b (g*u) + 100*k

theorem project_interval {X : Type} {d : X → X → ℕ} (h : NatFour d δ)
    {a b u v z : X} (h₁ : d a v + d b u + δ < d a u + d b v)
    (hz : d a z + d b z = d a b)
    (hv : d a b + d a v ≤ 2*d a z + d b v)
    (hu : 2*d a z + d b u ≤ d a b + d a u) :
    d u z + d z v ≤ d u v + 3*δ := by
  have h₂ := h.four a u b v
  have h₃ := h.four a b z u
  have h₄ := h.four a b z v
  rw [h.symm u b] at h₂
  rw [h.symm u z]
  omega

theorem osc_bound (hf : GDfour c s δ) (hF : Frame c s A k H Y)
    (hk : 10 ≤ k) (hδ : 3*δ ≤ k/A^2) (hA : 2*k/A^2 ≤ k/10000000)
    (ha : ClearSide c s Y δ k a) (hb : ClearSide c s Y δ k b) :
    Oscillation c s Y k a b := by
  let d := graphDist c s
  have h := gd_natFour hf
  intro g u hu v hv
  by_contra! hh
  let n := d a b
  let l := (n + d a (g*v) - d b (g*v) + 1) / 2
  let r := 3*k/2
  have hδ' : δ ≤ k := by
    have hh' := Nat.div_le_self k (A^2)
    omega
  change d a (g*v) + d b (g*u) + 100*k < d a (g*u) + d b (g*v) at hh
  have h₁ : d b (g*v) ≤ n + d a (g*v) := by
    have := h.tri b a (g*v)
    rw [h.symm b a] at this
    exact this
  have h₂ : d a (g*u) ≤ n + d b (g*u) := h.tri a b (g*u)
  have h₃ : n + d a (g*v) ≤ 2*l + d b (g*v) := by unfold l; omega
  have h₄ : 2*(l+r+r) + d b (g*u) ≤ n + d a (g*u) := by unfold l r; omega
  have h₅ : l+r+r ≤ n := by omega
  obtain ⟨f,hf₀,hf₁,hf'⟩ := gd_segments c s a b
  have left (i : ℕ) (hi : i ≤ n) : d a (f i) = i := by
    have he := hf' 0 i (by omega) hi
    rw [hf₀,Nat.sub_zero] at he
    exact he
  have right (i : ℕ) (hi : i ≤ n) : d b (f i) = n-i := by
    have he := hf' i _ hi le_rfl
    rw [hf₁,h.symm] at he
    exact he
  have near (i : ℕ) (hi : l ≤ i) (hi' : i ≤ l+r+r) :
      ∃ w ∈ Y, d (f i) (g*w) ≤ k/10000000 := by
    have hl := left i (by omega)
    have hr := right i (by omega)
    have he : d (g*u) (f i) + d (f i) (g*v) ≤ d (g*u) (g*v) + 3*δ := by
      apply project_interval h (a := a) (b := b)
      · change d a (g*v) + d b (g*u) + δ < d a (g*u) + d b (g*v)
        omega
      · change d a (f i) + d b (f i) = n
        omega
      · change n + d a (g*v) ≤ 2*d a (f i) + d b (g*v)
        omega
      · change 2*d a (f i) + d b (g*u) ≤ n + d a (g*u)
        omega
    unfold d at he
    rw [gd_left c s g u v] at he
    obtain ⟨w,hw,hz⟩ := hF.2.2.2.1 u hu v hv (g⁻¹*f i) (by
      rw [← gd_left c s g u (g⁻¹*f i),← gd_left c s g (g⁻¹*f i) v,mul_inv_cancel_left]
      omega)
    rw [← gd_left c s g (g⁻¹*f i) w,mul_inv_cancel_left] at hz
    exact ⟨w,hw,hz.trans hA⟩
  have h₆ := left (l+r) (by omega)
  have h₇ := right (l+r) (by omega)
  have h₈ := left l (by omega)
  have h₉ := right (l+r+r) h₅
  have h₁₀ : d (f l) (f (l+r)) = r := (hf' l (l+r) (by omega) (by change _ ≤ n; omega)).trans
    (by omega)
  have h₁₁ : d (f (l+r)) (f (l+r+r)) = r :=
    (hf' (l+r) (l+r+r) (by omega) h₅).trans (by omega)
  have hc := h.four a b (f (l+r)) 1
  have hd := h.tri (f l) (f (l+r)) 1
  have he := h.tri (f (l+r+r)) (f (l+r)) 1
  rw [h.symm (f (l+r+r)) (f (l+r))] at he
  change NatFour d δ at h
  change d a b + d (f (l+r)) 1 ≤ max (d a (f (l+r))+d b 1)
    (d a 1 + d b (f (l+r))) + δ at hc
  change d (f l) 1 ≤ d (f l) (f (l+r)) + d (f (l+r)) 1 at hd
  change d (f (l+r+r)) 1 ≤ d (f (l+r)) (f (l+r+r)) + d (f (l+r)) 1 at he
  have hn : d a b = n := rfl
  by_cases hside : d a (f (l+r)) + d (f (l+r)) 1 ≤ d a 1 + δ
  · apply ha g (f l) (f (l+r)) _ hside h₁₀ (near _ le_rfl (by omega)) (near _ (by omega) (by omega))
    change d a (f l) + d (f l) 1 ≤ d a 1 + δ
    omega
  · refine hb g (f (l+r)) (f (l+r+r)) ?_ ?_ h₁₁ (near _ (by omega) (by omega))
      (near _ (by omega) le_rfl)
    · change d b (f (l+r)) + d (f (l+r)) 1 ≤ d b 1 + δ
      omega
    · change d b (f (l+r+r)) + d (f (l+r+r)) 1 ≤ d b 1 + δ
      omega

end

noncomputable section
open Classical
variable {X : Type} {d : X → X → ℕ} {δ L K : ℕ}

theorem natFour_mul (h : NatFour d δ) (K : ℕ) :
    NatFour (fun x y => K*d x y) (K*δ) := by
  refine ⟨fun x => by rw [h.self,mul_zero],fun x y => by rw [h.symm x y],?_,?_⟩
  · intro x y z
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (h.tri x y z)
  · intro x y z w
    have hh := Nat.mul_le_mul_left K (h.four x y z w)
    rwa [mul_add,mul_add,mul_max_of_nonneg _ _ (Nat.zero_le K),mul_add,mul_add] at hh

theorem coarse_detour (δ L K : ℕ) (hk : 0 < K) :
    ∃ B, ∀ {X : Type} {d : X → X → ℕ} {n : ℕ} {f : ℕ → X},
      NatFour d δ → StepBound d f n L →
      (∀ i j : ℕ, i ≤ j → j ≤ n → j-i ≤ K*(d (f i) (f j)+1)) → Detour d f n B := by
  obtain ⟨B,hB⟩ := uniform_detour (K*δ) (K*L) K
  refine ⟨B,?_⟩
  intro X d n f hf hs hl
  have h₁ : StepBound (fun x y => K*d x y) f n (K*L) := by
    intro i j hi hj
    rw [mul_assoc]
    exact Nat.mul_le_mul_left K (hs i j hi hj)
  have h₂ := hB (natFour_mul hf K) h₁ (by
    intro i j hi hj
    have h := hl i j hi hj
    rw [mul_add,mul_one] at h
    omega)
  intro i j k a b c
  have h := h₂ i j k a b c
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [mul_add,mul_add K (d (f i) (f k))]
  exact h.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hk) _)

variable {c : Con Base} {s t : Labels} {B : Finset Word} {w : Word}

theorem track_length {P : Word → Prop} (s : Labels) (ht : Tracks c P) :
    ∃ K : ℕ, 0 < K ∧ ∀ w, P w → w.length ≤ K*(graphDist c s 1 (ev c w)+1) := by
  obtain ⟨L,hL⟩ := md_le_gd c s
  obtain ⟨k,hk⟩ := ht.2
  refine ⟨(k+1)*(L+1),by positivity,?_⟩
  intro w hw
  obtain ⟨z,hz,hl⟩ := len_rep c (ev c w)
  have h : c z (readLetters w) := c.eq.mp hz
  have hh := hL 1 (ev c w)
  rw [md,inv_one,one_mul,← hl] at hh
  change z.toWord.length ≤ _ at hh
  rw [mul_assoc]
  apply (hk w hw z h).trans
  exact Nat.mul_le_mul (by omega) (by rw [add_mul,one_mul,mul_add,mul_one]; omega)

theorem read_length (c : Con Base) (s t : Labels) (w : Word) (h : ∀ a ∈ w, a.1 ∈ t) :
    graphDist c s 1 (ev c w) ≤ (∑ a ∈ t, FreeGroup.norm a)*w.length := by
  induction w with
  | nil => rw [ev_nil,gd_self]; omega
  | cons a w ih =>
    have ha := Finset.single_le_sum (f := FreeGroup.norm) (fun _ _ => Nat.zero_le _)
      (h a (by simp))
    have hv : FreeGroup.norm (value a) ≤ ∑ b ∈ t, FreeGroup.norm b := by
      unfold value
      split
      · exact ha
      · rwa [FreeGroup.norm_inv_eq]
    have hl := gd_le_md c s 1 (c.mk' (value a))
    rw [md,inv_one,one_mul] at hl
    rw [ev_cons,List.length_cons,Nat.mul_succ,add_comm]
    exact (gd_mul _ _ _ _).trans (Nat.add_le_add (hl.trans ((len_mk_le _ _).trans hv))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

def letterPath (c : Con Base) (w : Word) (i : ℕ) := ev c (w.take i)

theorem letter_piece (c : Con Base) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ w.length) :
    ∃ v : Word, List.IsInfix v w ∧ v.length = j-i ∧
      ev c v = (letterPath c w i)⁻¹ * letterPath c w j := by
  let v := (w.drop i).take (j-i)
  have ht : w.take j = w.take i ++ v := by
    unfold v
    rw [← List.take_add,Nat.add_sub_of_le hi]
  refine ⟨v,⟨w.take i,w.drop j,by rw [← ht,List.take_append_drop]⟩,?_,?_⟩
  · unfold v
    rw [List.length_take,List.length_drop]
    omega
  · unfold letterPath
    rw [ht,ev_cat,inv_mul_cancel_left]

def Follows (c : Con Base) (s : Labels) (δ M : ℕ) (P : Word → Prop) : Prop :=
  let d := graphDist c s
  ∀ w, P w → ∀ z, d (ev c w) z + d z 1 ≤ d (ev c w) 1 + δ →
    ∃ i ≤ w.length, d z (letterPath c w i) ≤ M

theorem follows_good (hf : GDfour c s δ) (h : Tracks c (Good t B)) :
    ∃ M, Follows c s δ M (Good t B) := by
  obtain ⟨K,hk,hK⟩ := track_length s h
  let L := ∑ a ∈ t, FreeGroup.norm a
  obtain ⟨C,hC⟩ := coarse_detour δ L K hk
  refine ⟨C+δ+δ+L,?_⟩
  intro w hw z hz
  have hs : StepBound (graphDist c s) (letterPath c w) w.length L := by
    intro i j hi hj
    obtain ⟨v,hv,hl,he⟩ := letter_piece c hi hj
    have h' := read_length c s t v (good_chunk hw hv).1
    rwa [hl,he,gd_diff] at h'
  have hd := hC (gd_natFour hf) hs (by
    intro i j hi hj
    obtain ⟨v,hv,hl,he⟩ := letter_piece c hi hj
    have h' := hK v (good_chunk hw hv)
    rwa [hl,he,gd_diff] at h')
  apply close_to_path (gd_natFour hf) hs hd (C := δ)
  have h₁ : letterPath c w 0 = 1 := ev_nil c
  have h₂ : letterPath c w w.length = ev c w := by simp [letterPath]
  rw [h₁,h₂,gd_symm c s 1 z,gd_symm c s z (ev c w),gd_symm c s 1 (ev c w),add_comm]
  exact hz

end

noncomputable section
open Classical
variable {c : Con Base} {s : Labels} {Y : Set c.Quotient} {R : Finset c.Quotient}
  {δ k C : ℕ} {w : Word} {P : Word → Prop}

theorem avoids_between (hb : Barrier c s k Y R) (h : Avoids c R w)
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ w.length) (g : c.Quotient)
    (h₁ : k ≤ graphDist c s (letterPath c w i) (letterPath c w j))
    (h₂ : graphDist c s (letterPath c w i) (letterPath c w j) ≤ 2*k)
    (h₃ : ∃ u ∈ Y, graphDist c s (letterPath c w i) (g*u) ≤ k/1000000)
    (h₄ : ∃ v ∈ Y, graphDist c s (letterPath c w j) (g*v) ≤ k/1000000) : False := by
  obtain ⟨v,hv,_,he⟩ := letter_piece c hi hj
  apply h v hv
  change ev c v ∈ R
  rw [he,show (letterPath c w i)⁻¹ * letterPath c w j =
    (g⁻¹ * letterPath c w i)⁻¹ * (g⁻¹ * letterPath c w j) by group]
  refine hb _ _ (by rw [gd_left]; exact h₁) (by rw [gd_left]; exact h₂) ?_ ?_
  · obtain ⟨x,hx,hx'⟩ := h₃
    exact ⟨x,hx,by rw [← gd_left c s g (g⁻¹ * letterPath c w i) x,mul_inv_cancel_left]; exact hx'⟩
  · obtain ⟨x,hx,hx'⟩ := h₄
    exact ⟨x,hx,by rw [← gd_left c s g (g⁻¹ * letterPath c w j) x,mul_inv_cancel_left]; exact hx'⟩

theorem clear_of_avoids (hb : Barrier c s k Y R) (hf : Follows c s δ C P)
    (hk : 10000000*(C+1) ≤ k) (hw : P w) (h : Avoids c R w) :
    ClearSide c s Y δ k (ev c w) := by
  intro g x y hx hy he hx' hy'
  obtain ⟨i,hi,hxi⟩ := hf w hw x hx
  obtain ⟨j,hj,hyj⟩ := hf w hw y hy
  have near (z a : c.Quotient) (h₁ : graphDist c s z a ≤ C)
      (h₂ : ∃ u ∈ Y, graphDist c s z (g*u) ≤ k/10000000) :
      ∃ u ∈ Y, graphDist c s a (g*u) ≤ k/1000000 := by
    obtain ⟨u,hu,hu'⟩ := h₂
    have hh := gd_tri c s a z (g*u)
    rw [gd_symm c s a z] at hh
    exact ⟨u,hu,by omega⟩
  have ha := near _ _ hxi hx'
  have hb' := near _ _ hyj hy'
  have h₁ := gd_tri c s x (letterPath c w i) y
  have h₂ := gd_tri c s (letterPath c w i) (letterPath c w j) y
  have h₃ := gd_tri c s (letterPath c w i) x (letterPath c w j)
  have h₄ := gd_tri c s x y (letterPath c w j)
  rw [gd_symm c s (letterPath c w j) y] at h₂
  rw [gd_symm c s (letterPath c w i) x] at h₃
  rcases le_total i j with hij|hji
  · exact avoids_between hb h hij hj g (by omega) (by omega) ha hb'
  · exact avoids_between hb h hji hi g (by rw [gd_symm]; omega) (by rw [gd_symm]; omega) hb' ha

def ConeClaim : Prop :=
  ∃ Δ : ℕ, ∀ L : ℕ, 1 ≤ L → ∃ A M : ℕ, 100000000 ≤ A ∧ 1000 ≤ M ∧
    ∀ (c : Con Base) (s : Labels), Stage c ∅ →
      ∃ K : ℕ, ∀ k ≥ K, ∀ (H : Subgroup c.Quotient) (Y : Set c.Quotient),
        Frame c s A k H Y →
        ∃ (e : Con Base) (D : c.Quotient → c.Quotient → ℕ),
          c ≤ e ∧ Stage e ∅ ∧ Kills c e H ∧ NatFour D Δ ∧
          (∀ x y, M*k*D x y ≤ graphDist c s x y + M*k) ∧
          (∀ x y : Base, e x y → D (c.mk' x) (c.mk' y) = 0) ∧
          (∀ x y, graphDist c s x y ≤ M*k*L → D x y = 0 → x = y) ∧
          ∀ a b, Oscillation c s Y k a b → SparseControl (graphDist c s) D (M*k) L a b

end

noncomputable section
open Classical
variable {c e : Con Base} {s t : Labels} {B : Finset Word} {R : Finset c.Quotient}
  {Y : Set c.Quotient} {D : c.Quotient → c.Quotient → ℕ} {S δ Δ J k : ℕ}

theorem persist_tracks (h : Tracks c (Good t B)) (hD : NatFour D Δ) (hw : Window Δ J)
    (hs : 0 < S)
    (hu : ∀ x y, S*D x y ≤ graphDist c s x y + S)
    (he : ∀ x y : Base, e x y → D (c.mk' x) (c.mk' y) = 0)
    (hi : ∀ x y, graphDist c s x y ≤ S*(2*J) → D x y = 0 → x = y)
    (hl : ∀ a b, Oscillation c s Y k a b → SparseControl (graphDist c s) D S (2*J) a b)
    (hclear : ∀ w, Good t B w → Avoids c R w → ClearSide c s Y δ k (ev c w))
    (ho : ∀ a b, ClearSide c s Y δ k a → ClearSide c s Y δ k b → Oscillation c s Y k a b) :
    Tracks e (fun w => Good t B w ∧ Avoids c R w) := by
  have hJ : 1 ≤ 2*J := by obtain ⟨t,_,ht⟩ := hw; omega
  have hb (a b : c.Quotient) (ha : ClearSide c s Y δ k a) (hb : ClearSide c s Y δ k b) :
      graphDist c s a b ≤ S*(40*D a b+1) :=
    sparse_bounds (gd_segments c s) (gd_symm c s) hD hw hs hu (hl a b (ho a b ha hb))
  constructor
  · intro u hu v hv huv
    have hz : D (ev c u) (ev c v) = 0 := he _ _ (e.eq.mp huv)
    have ht := hb _ _ (hclear u hu.1 hu.2) (hclear v hv.1 hv.2)
    rw [hz,mul_zero,zero_add] at ht
    exact h.1 hu.1 hv.1 (hi _ _ (ht.trans (Nat.mul_le_mul_left S hJ)) hz)
  · obtain ⟨K,_,hK⟩ := track_length s h
    refine ⟨K*(41*S+1),?_⟩
    intro w hw x hx
    have hnil : List.IsInfix ([] : Word) w := ⟨[],w,rfl⟩
    have h₁ := hclear [] (good_chunk hw.1 hnil) (fun u hu => hw.2 u (hu.trans hnil))
    rw [ev_nil] at h₁
    have ht := hb 1 (ev c w) h₁ (hclear w hw.1 hw.2)
    have hh := hu 1 (c.mk' x)
    have h₂ := gd_le_md c s 1 (c.mk' x)
    rw [md,inv_one,one_mul] at h₂
    have h₃ : graphDist c s 1 (c.mk' x) ≤ x.toWord.length := h₂.trans (len_mk_le c x)
    have h₄ := hD.tri 1 (c.mk' x) (ev c w)
    have h₅ : D (c.mk' x) (ev c w) = 0 := he _ _ hx
    rw [h₅,add_zero] at h₄
    have h₆ : D 1 (ev c w) ≤ x.toWord.length + 1 := by
      refine h₄.trans (Nat.le_of_mul_le_mul_left ?_ hs)
      rw [mul_add,mul_one]
      exact hh.trans (Nat.add_le_add_right (h₃.trans (Nat.le_mul_of_pos_left _ hs)) _)
    rw [mul_assoc]
    refine (hK w hw.1).trans (Nat.mul_le_mul_left K ?_)
    have h₇ := Nat.mul_le_mul_left S (show 40*D 1 (ev c w)+1 ≤ 41*(x.toWord.length+1) by omega)
    rw [mul_left_comm S 41] at h₇
    rw [add_mul,mul_assoc,one_mul]
    omega

theorem follows_common (hf : GDfour c s δ) (p : Finset Requests) (B : Requests → Finset Word)
    (ht : ∀ a ∈ p, Tracks c (Good a.2 (B a))) :
    ∃ C, ∀ a ∈ p, Follows c s δ C (Good a.2 (B a)) := by
  induction p using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a p ha ih =>
    obtain ⟨C,hC⟩ := ih (fun b hb => ht b (Finset.mem_insert_of_mem hb))
    obtain ⟨M,hM⟩ := follows_good hf (ht a (Finset.mem_insert_self _ _))
    refine ⟨max M C,?_⟩
    intro b hb w hw z hz
    rcases Finset.mem_insert.mp hb with rfl|hb
    · obtain ⟨i,hi,h⟩ := hM w hw z hz
      exact ⟨i,hi,h.trans (le_max_left _ _)⟩
    · obtain ⟨i,hi,h⟩ := hC b hb w hw z hz
      exact ⟨i,hi,h.trans (le_max_right _ _)⟩

theorem fillingFrom (h : ConeClaim) : FillingClaim := by
  obtain ⟨Δ,h⟩ := h
  obtain ⟨J,hJ⟩ := window_exists Δ
  have hL : 1 ≤ 2*J := by obtain ⟨t,_,ht⟩ := hJ; omega
  obtain ⟨A,M,hA,hM,h⟩ := h (2*J) hL
  refine ⟨A,by omega,?_⟩
  intro c s p B hp ht
  obtain ⟨δ,hf⟩ := gd_hyperbolic hp s
  obtain ⟨C,hC⟩ := follows_common hf p B ht
  obtain ⟨K,hK⟩ := h c s ⟨hp.1,hp.2.1,hp.2.2.1,by simp⟩
  refine ⟨K+10000000*(C+1)+3*δ*A^2,?_⟩
  intro k hk H Y R hF hR
  obtain ⟨e,D,hle,hp',hkill,hD,hu,he,hi,hl⟩ := hK k (by omega) H Y hF
  have h₀ : 0 < A^2 := by positivity
  have h₁ : 3*δ ≤ k/A^2 := (Nat.le_div_iff_mul_le h₀).mpr (by omega)
  have h₂ : 2*k/A^2 ≤ k/10000000 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 10000000)]
    have hn : 2*10000000 ≤ A^2 := by nlinarith
    have h₃ := Nat.div_mul_le_self (2*k) (A^2)
    have h₄ := Nat.mul_le_mul_left (2*k/A^2) hn
    rw [mul_left_comm _ 2] at h₄
    exact Nat.le_of_mul_le_mul_left (h₄.trans h₃) (by decide : 0 < 2)
  refine ⟨e,hle,hp',hkill,fun a ha => ?_⟩
  exact persist_tracks (ht a ha) hD hJ (Nat.mul_pos (by omega) (by omega)) hu he hi hl
    (fun _ hw hv => clear_of_avoids hR (hC a ha) (by omega) hw hv)
    (fun _ _ => osc_bound hf hF (by omega) h₁ h₂)

end

structure Walls (G I : Type) [Group G] [MulAction G I] where
  d : G → G → ℕ
  k : ℕ
  A : ℕ
  pos : 0 < k
  scale : 100000000*k ≤ A*k
  hyper : NatFour d k
  left : ∀ g x y, d (g*x) (g*y) = d x y
  sep : ∀ x y, d x y = 0 → x = y
  seg : Segments d
  face : I → Set G
  cover : ∀ x, ∃ C, x ∈ face C
  trans : ∀ (g : G) C x, x ∈ face C → g*x ∈ face (g • C)
  proj : I → G → G
  lands : ∀ C x, proj C x ∈ face C
  comm : ∀ (g : G) C x, proj (g • C) (g*x) = g*proj C x
  gate : ∀ C x y, y ∈ face C → d x (proj C x) + d (proj C x) y ≤ d x y + k
  small : ∀ C D, C ≠ D → ∀ x ∈ face D, ∀ y ∈ face D, d (proj C x) (proj C y) ≤ 50*k
  moves : ∀ (g : G) (C : I), g • C = C → g ≠ 1 → ∀ x, A*k ≤ d x (g*x)
  convex : ∀ C x, x ∈ face C → ∀ y ∈ face C, ∀ z, d x z + d z y ≤ d x y →
    ∃ w ∈ face C, d z w ≤ k

namespace Walls

variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I)

def spanAt (C : I) (x y : G) := P.d (P.proj C x) (P.proj C y)

theorem flip (C : I) (x y : G) : P.spanAt C x y = P.spanAt C y x :=
  P.hyper.symm _ _

theorem add (C : I) (x y z : G) :
    P.spanAt C x z ≤ P.spanAt C x y + P.spanAt C y z :=
  P.hyper.tri _ _ _

theorem shift (g : G) (C : I) (x y : G) :
    P.spanAt (g • C) (g*x) (g*y) = P.spanAt C x y := by
  rw [spanAt, P.comm, P.comm, P.left]
  rfl

theorem fix_inv {r : G} {C : I} (hr : r • C = C) : r⁻¹ • C = C := by
  simpa only [inv_smul_smul] using (congrArg (r⁻¹ • ·) hr).symm

theorem wide {C : I} {x y : G} (h : 3*P.k < P.spanAt C x y) :
    P.d x (P.proj C x) + P.spanAt C x y + P.d y (P.proj C y) ≤ P.d x y + 3*P.k := by
  have h₁ := P.gate C x _ (P.lands C y)
  have h₂ := P.gate C y _ (P.lands C x)
  have h₃ := P.hyper.four x (P.proj C y) y (P.proj C x)
  rw [P.hyper.symm (P.proj C y) (P.proj C x),P.hyper.symm (P.proj C y) y] at h₃
  rw [P.hyper.symm (P.proj C y) (P.proj C x)] at h₂
  unfold spanAt at *
  omega

theorem lip (C : I) (x y : G) : P.spanAt C x y ≤ P.d x y + 3*P.k := by
  by_cases h : 3*P.k < P.spanAt C x y
  · have := P.wide h; omega
  omega

theorem across {C D : I} (h : C ≠ D) {u v : G} (hu : u ∈ P.face C) (hv : v ∈ P.face D)
    (x : G) : P.spanAt C x v ≤ 100*P.k ∨ P.spanAt D x u ≤ 100*P.k := by
  by_cases hx : P.spanAt C x v ≤ 100*P.k
  · exact .inl hx
  right
  let p := P.proj C x
  let w := P.proj D x
  let b := P.proj D p
  have hs : P.spanAt C w v ≤ 50*P.k := P.small C D h w (P.lands D x) v hv
  have ha := P.add C x w v
  have hw := P.wide (show 3*P.k < P.spanAt C x w by omega)
  have h₁ : P.d x p + P.d p w ≤ P.d x w + 3*P.k := by
    have ht := P.hyper.tri p (P.proj C w) w
    rw [P.hyper.symm (P.proj C w) w] at ht
    unfold spanAt at hw
    unfold p at *
    omega
  have h₂ : P.d x w + P.d w b ≤ P.d x b + P.k := P.gate D x b (P.lands D p)
  have h₃ : P.d p b + P.d b w ≤ P.d p w + P.k := P.gate D p w (P.lands D x)
  rw [P.hyper.symm b w] at h₃
  have h₄ := P.hyper.tri x p b
  have h₅ : P.spanAt D p u ≤ 50*P.k := P.small D C h.symm p (P.lands C x) u hu
  have h₆ := P.add D x p u
  change P.d w b + _ ≥ _ at h₆
  omega

theorem far {C : I} {r : G} (hr : r • C = C) (hne : r ≠ 1) (x : G) :
    P.A*P.k ≤ P.spanAt C x (r*x) := by
  have he := P.comm r C x
  rw [hr] at he
  rw [spanAt,he]
  exact P.moves r C hr hne _

def Shorten (x y : G) : Prop :=
  ∃ (C : I) (r : G), r • C = C ∧ P.A*P.k ≤ P.spanAt C x y + 20000*P.k ∧
    P.spanAt C x (r*y) ≤ 20000*P.k

theorem Shorten.move {P : Walls G I} {x y : G} (h : P.Shorten x y) (g : G) :
    P.Shorten (g*x) (g*y) := by
  obtain ⟨C,r,hr,ha,hb⟩ := h
  refine ⟨g • C,g*r*g⁻¹,?_,by rwa [P.shift],?_⟩
  · rw [mul_smul,inv_smul_smul,mul_smul,hr]
  · rwa [mul_assoc (g*r),inv_mul_cancel_left,mul_assoc,P.shift]

end Walls

namespace Walls

variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I)

def kernelGroup (_ : Walls G I) : Subgroup G :=
  Subgroup.closure {r : G | ∃ C : I, r • C = C}

def Link (x y : G) : Prop :=
  P.d x y ≤ 1000*P.k ∨ ∃ C, x ∈ P.face C ∧ y ∈ P.face C

def Reduction : Prop :=
  ∀ x : G, ∀ n ∈ P.kernelGroup, x ≠ n*x → P.Shorten x (n*x)

def RootFree : Prop :=
  ∀ g : G, ∀ n : ℕ, 0 < n → g^n ∈ P.kernelGroup → g ∈ P.kernelGroup

structure Electric (E : G → G → ℕ) : Prop where
  four : NatFour E 82
  seg : Segments E
  sep : ∀ x y, E x y = 0 → x = y
  left : ∀ g x y, E (g*x) (g*y) = E x y
  unit : ∀ x y, E x y ≤ 1 ↔ P.Link x y
  upper : ∀ x y, 1000*P.k*E x y ≤ P.d x y + 1000*P.k
  rotate : ∀ C x y, 1000000*P.k < P.spanAt C x y → ∀ r : G, r • C = C → E x (r*y) ≤ E x y

structure Descent (L : ℕ) (D : G → G → ℕ) : Prop where
  four : NatFour D 82
  upper : ∀ x y, 1000*P.k*D x y ≤ P.d x y + 1000*P.k
  vanish : ∀ x y, y*x⁻¹ ∈ P.kernelGroup → D x y = 0
  localEq : ∀ x y, P.d x y ≤ 1000*P.k*L → D x y = 0 → x = y
  chain : ∀ x y, ∃ n ∈ P.kernelGroup, ∃ f : ℕ → G, f 0 = x ∧ f (D x y) = n*y ∧
    ∀ i < D x y, P.Link (f i) (f (i+1))
  shortChain : ∀ x y, P.d x y ≤ 1000*P.k*L →
    ∃ f : ℕ → G, f 0 = x ∧ f (D x y) = y ∧ ∀ i < D x y, P.Link (f i) (f (i+1))

end Walls

def Intrinsic : Prop :=
  ∀ {G I : Type} [Group G] [MulAction G I] (P : Walls G I),
    (∀ g : G, ∀ n : ℕ, 0 < n → g^n = 1 → g = 1) → ∀ L : ℕ,
    100000000*(L+1) ≤ P.A → P.RootFree ∧ ∃ D, P.Descent L D

namespace Walls
variable {G I : Type} [Group G] [MulAction G I] {S : I → Prop} {T : Set G}

def turns (G : Type) [Group G] {I : Type} [MulAction G I] (S : I → Prop) : Subgroup G :=
  Subgroup.closure {r : G | ∃ C, S C ∧ r • C = C}

theorem in_turns {C : I} (h : S C) {r : G} (hr : r • C = C) :
    r ∈ turns G S := Subgroup.subset_closure ⟨C,h,hr⟩

def sweep (S : I → Prop) (T : Set G) : Set G :=
  {z | ∃ g ∈ turns G S, ∃ u ∈ T, g*u = z}

theorem into_sweep (S : I → Prop) : T ⊆ sweep S T :=
  fun x hx => ⟨1,(turns G S).one_mem,x,hx,one_mul x⟩

theorem sweep_mul {r x : G} (h : r ∈ turns G S) (hx : x ∈ sweep S T) :
    r*x ∈ sweep S T := by
  obtain ⟨g,hg,u,hu,rfl⟩ := hx
  exact ⟨r*g,(turns G S).mul_mem h hg,u,hu,mul_assoc _ _ _⟩

def Keeps (W : Set G) (g : G) : Prop := ∀ x ∈ W, g*x ∈ W

theorem sweep_keeps {g : G} (h : ∀ C, S C → S (g • C)) (ht : Keeps T g) :
    Keeps (sweep S T) g := by
  rintro _ ⟨u,hu,x,hx,rfl⟩
  have hh : g*u*g⁻¹ ∈ turns G S := by
    unfold turns at hu
    induction hu using Subgroup.closure_induction with
    | mem r hr =>
      obtain ⟨C,hC,he⟩ := hr
      exact in_turns (h C hC) (by rw [mul_smul,inv_smul_smul,mul_smul,he])
    | one => simpa only [mul_one,mul_inv_cancel] using (turns G S).one_mem
    | mul a b _ _ ha hb =>
      rw [show g*(a*b)*g⁻¹ = g*a*g⁻¹*(g*b*g⁻¹) by group]
      exact (turns G S).mul_mem ha hb
    | inv a _ ha =>
      rw [show g*a⁻¹*g⁻¹ = (g*a*g⁻¹)⁻¹ by group]
      exact (turns G S).inv_mem ha
  exact ⟨_,hh,_,ht x hx,by group⟩

inductive Ray (S : I → Prop) (T : Set G) : Option I → G → Prop where
  | stop {x} : x ∈ T → Ray S T none x
  | step {C : I} {r : G} {i : Option I} {x : G} : S C → r • C = C → r ≠ 1 →
      i ≠ some C → Ray S T i x → Ray S T (some C) (r*x)

theorem ray_mul {C : I} {r z : G} {i : Option I} (hc : S C) (hr : r • C = C)
    (h : Ray S T i z) : ∃ j, Ray S T j (r*z) := by
  by_cases he : r = 1
  · rw [he,one_mul]; exact ⟨_,h⟩
  by_cases hi : i = some C
  · subst i
    cases h with
    | @step _ a j x _ ha _ hj hx =>
      rw [← mul_assoc]
      by_cases ht : r*a = 1
      · rw [ht,one_mul]; exact ⟨_,hx⟩
      exact ⟨_,.step hc (by rw [mul_smul,ha,hr]) ht hj hx⟩
  exact ⟨_,.step hc hr he hi h⟩

theorem sweep_ray {z : G} (hz : z ∈ sweep S T) : ∃ i, Ray S T i z := by
  obtain ⟨g,hg,u,hu,rfl⟩ := hz
  unfold turns at hg
  induction hg using Subgroup.closure_induction_left with
  | one => rw [one_mul]; exact ⟨_,.stop hu⟩
  | mul_left r h _ _ ih =>
    obtain ⟨C,hC,hr⟩ := h
    obtain ⟨i,hi⟩ := ih
    rw [mul_assoc]
    exact ray_mul hC hr hi
  | inv_mul_cancel r h _ _ ih =>
    obtain ⟨C,hC,hr⟩ := h
    obtain ⟨i,hi⟩ := ih
    rw [mul_assoc]
    exact ray_mul hC (fix_inv hr) hi

end Walls

namespace Walls
variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I) {W O : Set G} {C D : I}

def Big (W : Set G) (C : I) : Prop :=
  ∃ x ∈ W, ∃ y ∈ W, 10000*P.k < P.spanAt C x y

def Pick (W : Set G) (C : I) : Prop :=
  ¬P.Big W C ∧ ((∃ x ∈ W, ∃ y ∈ W, 1000*P.k < P.spanAt C x y) ∨
    ∃ x ∈ W, ∃ u ∈ P.face C, P.d x u ≤ 1)

def layer (W : Set G) : Set G := {x | x ∈ W ∨ ∃ C, P.Pick W C ∧ x ∈ P.face C}

def SmallOn (W : Set G) (C : I) : Prop := ¬ P.Big W C ∧ ¬ P.Pick W C

theorem pick_shift {g : G} (hg : Keeps W g) (hi : Keeps W g⁻¹)
    (C : I) (hc : P.Pick W C) : P.Pick W (g • C) := by
  constructor
  · rintro ⟨x,hx,y,hy,hh⟩
    apply hc.1
    refine ⟨_,hi x hx,_,hi y hy,?_⟩
    have := P.shift g⁻¹ (g • C) x y
    rw [inv_smul_smul] at this
    rwa [this]
  rcases hc.2 with ⟨x,hx,y,hy,hh⟩ | ⟨x,hx,u,hu,hh⟩
  · exact .inl ⟨_,hg x hx,_,hg y hy,by rwa [P.shift]⟩
  exact .inr ⟨_,hg x hx,_,P.trans g C u hu,by rwa [P.left]⟩

theorem layer_keeps {g : G} (hg : Keeps W g) (hi : Keeps W g⁻¹) : Keeps (P.layer W) g := by
  rintro x (hx|⟨C,hC,hx⟩)
  · exact .inl (hg x hx)
  exact .inr ⟨_,P.pick_shift hg hi C hC,P.trans g C x hx⟩

theorem near_pick (hc : P.Pick W C) (h : D ≠ C) {u : G} (hu : u ∈ P.face C) :
    ∃ w ∈ W, P.spanAt D u w ≤ 200*P.k := by
  rcases hc.2 with ⟨x,hx,y,hy,hh⟩ | ⟨x,hx,v,hv,hh⟩
  · let v := P.proj D x
    have hv : v ∈ P.face D := P.lands _ _
    have h₁ := P.across h hv hu x
    have h₂ := P.across h hv hu y
    have h₃ := P.add C x v y
    rw [P.flip C v y] at h₃
    rw [P.flip D x u] at h₁
    rw [P.flip D y u] at h₂
    by_cases he : P.spanAt D u x ≤ 200*P.k
    · exact ⟨_,hx,he⟩
    exact ⟨_,hy,by omega⟩
  · have h₁ : P.spanAt D u v ≤ 50*P.k := P.small D C h _ hu _ hv
    have h₂ := P.lip D x v
    have h₃ := P.add D u v x
    rw [P.flip D v x] at h₃
    have := P.pos
    exact ⟨_,hx,by omega⟩

theorem near_layer (hD : ¬P.Big W D) {x : G} (hx : x ∈ P.layer W) (he : x ∉ P.face D)
    {w : G} (hw : w ∈ W) : P.spanAt D x w ≤ 10200*P.k := by
  have ht (u : G) (hu : u ∈ W) : P.spanAt D u w ≤ 10000*P.k :=
    le_of_not_gt fun hh => hD ⟨u,hu,w,hw,hh⟩
  rcases hx with hx|⟨C,hC,hx⟩
  · have := ht _ hx; omega
  obtain ⟨v,hv,hh⟩ := P.near_pick hC (show D ≠ C from fun h => he (h ▸ hx)) hx
  have := ht v hv
  have := P.add D x v w
  omega

theorem layer_bound (hD : P.SmallOn W D) {x y : G} (hx : x ∈ P.layer W)
    (hy : y ∈ P.layer W) : P.spanAt D x y ≤ 1400*P.k := by
  have near (z : G) (hz : z ∈ P.layer W) : ∃ w ∈ W, P.spanAt D z w ≤ 200*P.k := by
    rcases hz with hz|⟨C,hC,hz⟩
    · exact ⟨z,hz,by rw [spanAt,P.hyper.self]; omega⟩
    exact P.near_pick hC (show D ≠ C from fun he => hD.2 (he ▸ hC)) hz
  obtain ⟨u,hu,h₁⟩ := near x hx
  obtain ⟨v,hv,h₂⟩ := near y hy
  have h₃ : P.spanAt D u v ≤ 1000*P.k :=
    le_of_not_gt fun hh => hD.2 ⟨hD.1,.inl ⟨u,hu,v,hv,hh⟩⟩
  have h₄ := P.add D x u y
  have h₅ := P.add D u v y
  rw [P.flip D v y] at h₅
  omega

end Walls

namespace Walls
variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I)
  {W O : Set G} {C D : I} {r x z w : G}

theorem other_face (hc : P.Pick W C) (hd : P.Pick W D) (h : D ≠ C)
    (hx : x ∈ P.face C) (hw : w ∈ W) : P.spanAt D x w ≤ 10200*P.k := by
  obtain ⟨v,hv,hh⟩ := P.near_pick hc h hx
  have ht : P.spanAt D v w ≤ 10000*P.k :=
    le_of_not_gt fun hu => hd.1 ⟨v,hv,w,hw,hu⟩
  have := P.add D x v w
  omega

theorem after_turn (hr : r • C = C) (hne : r ≠ 1)
    (hx : P.spanAt C x w ≤ 12000*P.k) : 50000*P.k < P.spanAt C (r*x) w := by
  have hh := P.far hr hne x
  have ht := P.add C x w (r*x)
  rw [P.flip C w (r*x)] at ht
  have hscale := P.scale
  have := P.pos
  omega

theorem turn_face (hr : r • C = C) (hx : x ∈ P.face C) : r*x ∈ P.face C := by
  simpa only [hr] using P.trans r C x hx

theorem after_other (hc : P.Pick W C) (hd : P.Pick W D) (h : D ≠ C)
    (hr : r • C = C) (hne : r ≠ 1) (hw : w ∈ W)
    (hx : x ∈ P.face C ∨ P.spanAt C x w ≤ 12000*P.k) :
    P.spanAt D (r*x) w ≤ 11000*P.k := by
  rcases hx with hx|hx
  · have := P.other_face hc hd h (P.turn_face hr hx) hw
    omega
  have ht := P.after_turn hr hne hx
  have hu := P.other_face hd hc h.symm (P.lands D x) hw
  have hv := P.other_face hc hd h (P.lands C x) hw
  have ha := P.across h.symm (P.lands C x) (P.lands D x) (r*x)
  have hb := P.add C (r*x) (P.proj D x) w
  have hf := P.add D (r*x) (P.proj C x) w
  omega

def Ready (C : I) (x w : G) : Prop :=
  x ∈ P.face C ∨ P.spanAt C x w ≤ 12000*P.k

theorem behind {T : Set G} {b : Prop}
    (ht : ∀ x ∈ T, ∀ C, P.Pick W C → ∀ w ∈ W,
      (b ∧ x ∈ P.face C) ∨ P.spanAt C x w ≤ 11000*P.k)
    {i : Option I} (hz : Ray (P.Pick W) T i z) (hc : P.Pick W C) (hi : i ≠ some C)
    (hw : w ∈ W) : (b ∧ z ∈ P.face C) ∨ P.spanAt C z w ≤ 11000*P.k := by
  induction hz generalizing C with
  | stop hx => exact ht _ hx C hc w hw
  | @step D r i x hd hr hn hne _ ih =>
    have hh : C ≠ D := fun he => hi (by rw [he])
    apply Or.inr
    apply P.after_other hd hc hh hr hn hw
    rcases ih hd hne with h|h
    · exact .inl h.2
    exact .inr (by omega)

theorem layer_behind {i : Option I} (hz : Ray (P.Pick W) (P.layer W) i z)
    (hc : P.Pick W C) (hi : i ≠ some C) (hw : w ∈ W) : P.Ready C z w := by
  have ht : ∀ x ∈ P.layer W, ∀ D, P.Pick W D → ∀ v ∈ W,
      (True ∧ x ∈ P.face D) ∨ P.spanAt D x v ≤ 11000*P.k := by
    intro x hx D hd v hv
    by_cases hh : x ∈ P.face D
    · exact .inl ⟨trivial,hh⟩
    have := P.near_layer hd.1 hx hh hv
    exact .inr (by omega)
  rcases P.behind ht hz hc hi hw with h|h
  · exact .inl h.2
  exact .inr (by omega)

theorem sweep_shorten (ho : O ⊆ W) (hs : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → P.Shorten x y)
    (x : G) (hx : x ∈ sweep (P.Pick W) O) (y : G) (hy : y ∈ sweep (P.Pick W) O)
    (hne : x ≠ y) : P.Shorten x y := by
  obtain ⟨g,hg,a,ha,rfl⟩ := hx
  have h₁ := sweep_mul ((turns G (P.Pick W)).inv_mem hg) hy
  have h₂ : a ≠ g⁻¹*y := fun he => hne (by rw [he,mul_inv_cancel_left])
  suffices P.Shorten a (g⁻¹*y) by simpa only [mul_inv_cancel_left] using this.move g
  obtain ⟨i,hi⟩ := sweep_ray h₁
  generalize g⁻¹*y = z at hi h₂ ⊢
  cases hi with
  | stop hz => exact hs _ ha _ hz h₂
  | @step C r i u hc hr hn hne hu =>
    have ht : ∀ x ∈ O, ∀ D, P.Pick W D → ∀ w ∈ W,
        (False ∧ x ∈ P.face D) ∨ P.spanAt D x w ≤ 11000*P.k := by
      intro x hx D hd w hw
      have hh : P.spanAt D x w ≤ 10000*P.k :=
        le_of_not_gt fun h => hd.1 ⟨x,ho hx,w,hw,h⟩
      exact .inr (by omega)
    have hh := (P.behind ht hu hc hne (ho ha)).resolve_left (fun h => h.1)
    have hl := P.far hr hn u
    have ha' := P.add C u a (r*u)
    refine ⟨C,r⁻¹,fix_inv hr,by omega,?_⟩
    rw [inv_mul_cancel_left,P.flip]
    omega

end Walls

namespace Walls
variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I)
  {W O : Set G} {C D : I} {r x z w : G}

def Unused (W : Set G) (D : I) : Prop :=
  ∀ g ∈ turns G (P.Pick W), P.SmallOn W (g • D)

theorem before_bound (hc : P.Pick W C) (hd : P.SmallOn W D) (hr : r • C = C)
    (hne : r ≠ 1) (_hw : w ∈ W) (hx : P.Ready C x w) (hz : P.Ready C z w) :
    P.spanAt D (r*z) (P.proj C x) ≤ 100*P.k ∨
      P.spanAt D x (P.proj C x) ≤ 100*P.k := by
  have hh : D ≠ C := fun h => hd.2 (h ▸ hc)
  rcases hx with hx|hx
  · have hu : P.spanAt D x (P.proj C x) ≤ 50*P.k :=
      P.small D C hh x hx _ (P.lands C x)
    exact .inr (by omega)
  rcases hz with hz|hz
  · have hu : P.spanAt D (r*z) (P.proj C x) ≤ 50*P.k :=
      P.small D C hh _ (P.turn_face hr hz) _ (P.lands C x)
    exact .inl (by omega)
  have hl := P.after_turn hr hne hz
  have h₁ := P.across hh.symm (P.lands C x) (P.lands D x) (r*z)
  have h₂ := P.across hh.symm (P.lands C x) (P.lands D x) x
  have h₃ := P.add C (r*z) (P.proj D x) w
  have h₄ := P.add C (P.proj D x) x w
  rw [P.flip C (P.proj D x) x] at h₄
  omega

theorem ray_bound {i : Option I} (hw : w ∈ W) (hz : Ray (P.Pick W) (P.layer W) i z)
    (hd : P.Unused W D) (hx : ∃ v ∈ P.layer W, P.spanAt D x v ≤ 100*P.k)
    (ha : ∀ C, i = some C → P.Pick W C → P.Ready C x w) :
    P.spanAt D x z ≤ 2000*P.k := by
  induction hz generalizing x D with
  | @stop z hz =>
    obtain ⟨v,hv,hh⟩ := hx
    have h₁ : P.SmallOn W D := by simpa only [one_smul] using hd 1 (Subgroup.one_mem _)
    have := P.layer_bound h₁ hv hz
    have := P.add D x v z
    omega
  | @step C r i z hc hr hn hne hz ih =>
    have h₁ : P.SmallOn W D := by simpa only [one_smul] using hd 1 (Subgroup.one_mem _)
    have h₂ := ha C rfl hc
    rcases P.before_bound hc h₁ hr hn hw h₂ (P.layer_behind hz hc hne hw) with h|h
    · obtain ⟨v,hv,hh⟩ := hx
      have ht := P.layer_bound h₁ hv (show P.proj C x ∈ P.layer W from .inr ⟨C,hc,P.lands C x⟩)
      have := P.add D x v (r*z)
      have hu := P.add D v (P.proj C x) (r*z)
      rw [P.flip D (P.proj C x) (r*z)] at hu
      omega
    have hu : P.Unused W (r⁻¹ • D) := by
      intro g hg
      rw [← mul_smul]
      exact hd _ ((turns G (P.Pick W)).mul_mem hg (in_turns hc (fix_inv hr)))
    have hv : ∃ v ∈ P.layer W, P.spanAt (r⁻¹ • D) (r⁻¹*x) v ≤ 100*P.k :=
      ⟨r⁻¹*P.proj C x,.inr ⟨C,hc,P.turn_face (fix_inv hr) (P.lands C x)⟩,by rwa [P.shift]⟩
    have ht := ih hu hv (by
      intro B hb hB
      have hh : B ≠ C := fun he => hne (by rw [hb,he])
      have he := P.after_other hc hB hh (fix_inv hr) (inv_ne_one.mpr hn) hw h₂
      exact .inr (by omega))
    rwa [← P.shift r⁻¹ D x (r*z),inv_mul_cancel_left]

theorem sweep_bound (hw : w ∈ W) (hd : P.Unused W D) :
    ¬ P.Big (sweep (P.Pick W) (P.layer W)) D := by
  rintro ⟨_,⟨g,hg,x,hx,rfl⟩,y,hy,hh⟩
  have ht := sweep_mul ((turns G (P.Pick W)).inv_mem hg) hy
  obtain ⟨i,hi⟩ := sweep_ray ht
  have hu : P.Unused W (g⁻¹ • D) := by
    intro a ha
    rw [← mul_smul]
    exact hd _ ((turns G (P.Pick W)).mul_mem ha ((turns G (P.Pick W)).inv_mem hg))
  have he := P.ray_bound hw hi hu (x := x) ⟨x,hx,by rw [spanAt,P.hyper.self]; omega⟩ (by
    intro C _ hc
    by_cases h : x ∈ P.face C
    · exact .inl h
    have := P.near_layer hc.1 hx h hw
    exact .inr (by omega))
  rw [← P.shift g⁻¹ D (g*x) y,inv_mul_cancel_left] at hh
  omega

end Walls

namespace Walls
variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I)
  {W O : Set G} {C D : I} {r x z w : G}

def Active (W O : Set G) (C : I) : Prop :=
  P.face C ⊆ W ∧ ∀ r : G, r • C = C → Keeps W r ∧ Keeps O r

def Mill (W O : Set G) : Prop :=
  O ⊆ W ∧ (∀ x ∈ O, ∀ y ∈ O, x ≠ y → P.Shorten x y) ∧
    ∀ C, P.Big W C → P.Active W O C

def grow (W : Set G) := sweep (P.Pick W) (P.layer W)

def growOrbit (W O : Set G) := sweep (P.Pick W) O

theorem into_grow (W : Set G) : W ⊆ P.grow W :=
  fun _ h => into_sweep _ (show _ ∈ P.layer W from .inl h)

theorem active_grow (hm : P.Mill W O) (hc : ¬P.SmallOn W C) :
    P.Active (P.grow W) (P.growOrbit W O) C := by
  by_cases hb : P.Big W C
  · obtain ⟨hf,hr⟩ := hm.2.2 C hb
    refine ⟨hf.trans (P.into_grow W),?_⟩
    intro r h
    obtain ⟨hg,ho⟩ := hr r h
    have hi := (hr r⁻¹ (fix_inv h)).1
    exact ⟨sweep_keeps (P.pick_shift hg hi) (P.layer_keeps hg hi),
      sweep_keeps (P.pick_shift hg hi) ho⟩
  have hp : P.Pick W C := of_not_not fun h => hc ⟨hb,h⟩
  refine ⟨fun x hx => into_sweep _ (show x ∈ P.layer W from .inr ⟨C,hp,hx⟩),?_⟩
  intro r hr
  exact ⟨fun _ hx => sweep_mul (in_turns hp hr) hx,fun _ hx => sweep_mul (in_turns hp hr) hx⟩

theorem extend_mill (hm : P.Mill W O) (hw : w ∈ W) :
    P.Mill (P.grow W) (P.growOrbit W O) := by
  refine ⟨?_,P.sweep_shorten hm.1 hm.2.1,?_⟩
  · rintro _ ⟨g,hg,x,hx,rfl⟩
    exact ⟨g,hg,x,.inl (hm.1 hx),rfl⟩
  intro C hc
  have hu : ¬P.Unused W C := fun h => P.sweep_bound hw h hc
  unfold Unused at hu
  push Not at hu
  obtain ⟨g,hg,hg'⟩ := hu
  have hi := (turns G (P.Pick W)).inv_mem hg
  obtain ⟨hf,hr⟩ := P.active_grow hm hg'
  constructor
  · intro x hx
    have ht := sweep_mul hi (hf (P.trans g C x hx))
    rwa [inv_mul_cancel_left] at ht
  intro r he
  obtain ⟨h₁,h₂⟩ := hr (g*r*g⁻¹) (by rw [mul_smul,inv_smul_smul,mul_smul,he])
  have aux (T : Set G) (ht : Keeps (sweep (P.Pick W) T) (g*r*g⁻¹)) :
      Keeps (sweep (P.Pick W) T) r := by
    intro x hx
    have hh := sweep_mul hi (ht _ (sweep_mul hg hx))
    rwa [show g⁻¹*(g*r*g⁻¹*(g*x)) = r*x by group] at hh
  exact ⟨aux _ h₁,aux _ h₂⟩

theorem grow_adjacent (hm : P.Mill W O) (hx : x ∈ W) (hz : P.d x z ≤ 1) :
    z ∈ P.grow W := by
  obtain ⟨C,hC⟩ := P.cover z
  by_cases he : P.Big W C
  · exact P.into_grow W ((hm.2.2 C he).1 hC)
  exact into_sweep _ (show z ∈ P.layer W from .inr ⟨C,⟨he,.inr ⟨_,hx,z,hC,hz⟩⟩,hC⟩)

end Walls

namespace Walls
variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I)

def Filled (x : G) (n : ℕ) (W : Set G) := ∀ z, P.d x z ≤ n → z ∈ W

theorem fill_mill (x : G) (n : ℕ) :
    ∃ W O, P.Mill W O ∧ x ∈ O ∧ P.Filled x n W := by
  induction n with
  | zero =>
    refine ⟨{x},{x},⟨fun _ h => h,?_,?_⟩,rfl,?_⟩
    · intro u hu v hv h
      change u = x at hu
      change v = x at hv
      exact (h (hu.trans hv.symm)).elim
    · rintro C ⟨u,hu,v,hv,hh⟩
      change u = x at hu
      change v = x at hv
      rw [hu,hv,spanAt,P.hyper.self] at hh
      omega
    · intro z hz
      exact (P.sep x z (by omega)).symm
  | succ n ih =>
    obtain ⟨W,O,hm,ho,hf⟩ := ih
    refine ⟨_,_,P.extend_mill hm (hm.1 ho),into_sweep _ ho,?_⟩
    intro z hz
    by_cases he : P.d x z ≤ n
    · exact P.into_grow W (hf z he)
    obtain ⟨f,h₀,h₁,hs⟩ := P.seg x z
    have ha := hs 0 n (by omega) (by omega)
    have hb := hs n _ (by omega) le_rfl
    rw [h₀] at ha
    rw [h₁] at hb
    exact P.grow_adjacent hm (hf (f n) (by omega)) (by omega)

theorem finite_support (x : G) {g : G} (hg : g ∈ P.kernelGroup) :
    ∃ n : ℕ, ∀ W O, P.Mill W O → P.Filled x n W → Keeps O g := by
  unfold kernelGroup at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0,fun _ _ _ _ z hz => by rwa [one_mul]⟩
  | mul_left r hr g _ ih =>
    obtain ⟨C,hC⟩ := hr
    obtain ⟨n,hn⟩ := ih
    by_cases he : r = 1
    · rw [he,one_mul]; exact ⟨_,hn⟩
    refine ⟨n + P.d x (r*x),?_⟩
    intro W O hm hf z hz
    have hh := hn W O hm (fun u hu => hf u (by omega)) z hz
    have hb : P.Big W C := by
      have hfar := P.far hC he x
      have hscale := P.scale
      have := P.pos
      exact ⟨x,hf x (by rw [P.hyper.self]; omega),r*x,hf _ (by omega),by omega⟩
    rw [mul_assoc]
    exact ((hm.2.2 C hb).2 r hC).2 _ hh
  | inv_mul_cancel r hr g _ ih =>
    obtain ⟨C,hC⟩ := hr
    obtain ⟨n,hn⟩ := ih
    by_cases he : r = 1
    · rw [he,inv_one,one_mul]; exact ⟨_,hn⟩
    refine ⟨n + P.d x (r*x),?_⟩
    intro W O hm hf z hz
    have hh := hn W O hm (fun u hu => hf u (by omega)) z hz
    have hb : P.Big W C := by
      have hfar := P.far hC he x
      have hscale := P.scale
      have := P.pos
      exact ⟨x,hf x (by rw [P.hyper.self]; omega),r*x,hf _ (by omega),by omega⟩
    rw [mul_assoc]
    exact ((hm.2.2 C hb).2 r⁻¹ (fix_inv hC)).2 _ hh

theorem shortening : P.Reduction := by
  intro x g hg he
  obtain ⟨n,hn⟩ := P.finite_support x hg
  obtain ⟨W,O,hm,ho,hf⟩ := P.fill_mill x n
  exact hm.2.1 x ho (g*x) (hn W O hm hf x ho) he

end Walls

namespace Walls
variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I)
  {C : I} {r x y g p q : G}

theorem rotation (hr : r • C = C) : r ∈ P.kernelGroup :=
  Subgroup.subset_closure ⟨C,hr⟩

theorem normal : P.kernelGroup.Normal := by
  constructor
  intro u hu g
  unfold kernelGroup at hu
  induction hu using Subgroup.closure_induction with
  | mem r hr =>
    obtain ⟨C,he⟩ := hr
    exact P.rotation (C := g • C) (by rw [mul_smul,inv_smul_smul,mul_smul,he])
  | one => rw [mul_one,mul_inv_cancel]; exact P.kernelGroup.one_mem
  | mul a b _ _ ha hb =>
    rw [show g*(a*b)*g⁻¹ = g*a*g⁻¹*(g*b*g⁻¹) by group]
    exact P.kernelGroup.mul_mem ha hb
  | inv a _ ha =>
    rw [show g*a⁻¹*g⁻¹ = (g*a*g⁻¹)⁻¹ by group]
    exact P.kernelGroup.inv_mem ha

theorem excess (h : 3*P.k < P.spanAt C x y) :
    P.d x (P.proj C x) + P.d (P.proj C x) y ≤ P.d x y + 3*P.k := by
  have hh := P.wide h
  unfold spanAt at hh
  have ht := P.hyper.tri (P.proj C x) (P.proj C y) y
  rw [P.hyper.symm (P.proj C y) y] at ht
  omega

theorem decrease (hr : r • C = C) (ha : P.A*P.k ≤ P.spanAt C x y + 20000*P.k)
    (hb : P.spanAt C x (r*y) ≤ 20000*P.k) : P.d x (r*y) < P.d x y := by
  have hl := P.scale
  have hk := P.pos
  have hh := P.wide (show 3*P.k < P.spanAt C x y by omega)
  have he := P.comm r C y
  rw [hr] at he
  have ht := P.hyper.tri x (P.proj C x) (r*y)
  have hu := P.hyper.tri (P.proj C x) (P.proj C (r*y)) (r*y)
  rw [P.hyper.symm (P.proj C (r*y)) (r*y),he,P.left] at hu
  unfold spanAt at hb
  rw [he] at hb
  omega

theorem endpoint_move (he : P.d x p + P.d p y ≤ P.d x y + 3*P.k)
    (hm : P.d y (g*y) = P.d x (g*x)) :
    P.d p (g*p) ≤ P.d x (g*x) + 4*P.k := by
  have h₁ := P.hyper.four x y p (g*p)
  have h₂ := P.hyper.tri x (g*x) (g*p)
  have h₃ := P.hyper.tri y (g*y) (g*p)
  rw [P.left] at h₂ h₃
  rw [P.hyper.symm y p] at h₃ h₁
  omega

theorem cross_sum (hp : p ∈ P.face C) (hq : q ∈ P.face C) (hg : g • C ≠ C) :
    P.d q (g*p) + P.d p (g*q) ≤ P.d p (g*p) + P.d q (g*q) + 102*P.k ∧
    2*P.d p q ≤ P.d p (g*p) + P.d q (g*q) + 102*P.k := by
  let a := P.proj C (g*p)
  let b := P.proj C (g*q)
  have hl : P.d a b ≤ 50*P.k := P.small C _ hg.symm _ (P.trans g C p hp) _ (P.trans g C q hq)
  have h₁ : P.d (g*p) a + P.d a p ≤ P.d (g*p) p + P.k := P.gate C _ _ hp
  have h₂ : P.d (g*q) b + P.d b q ≤ P.d (g*q) q + P.k := P.gate C _ _ hq
  rw [P.hyper.symm (g*p) p,P.hyper.symm a p,P.hyper.symm (g*p) a] at h₁
  rw [P.hyper.symm (g*q) q,P.hyper.symm (g*q) b] at h₂
  have h₃ := P.hyper.tri q b (g*p)
  have h₄ := P.hyper.tri b a (g*p)
  have h₅ := P.hyper.tri p a (g*q)
  have h₆ := P.hyper.tri a b (g*q)
  rw [P.hyper.symm q b] at h₃
  rw [P.hyper.symm b a] at h₄
  have h₇ := P.hyper.tri p a q
  have h₈ := P.hyper.tri a b q
  have h₉ := P.hyper.tri (g*p) a (g*q)
  rw [P.left,P.hyper.symm (g*p) a] at h₉
  omega

end Walls

namespace Walls
variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I)
  {C : I} {r x y g p q : G} {l : ℕ}

theorem double_move (hl : 20*P.k < l) (hm : ∀ t, l ≤ P.d t (g*t))
    (hp : P.d p (g*p) ≤ l+4*P.k) : 2*l ≤ P.d p (g*(g*p)) + 6*P.k := by
  obtain ⟨f,h₀,h₁,hs⟩ := P.seg p (g*p)
  let i := P.d p (g*p)/2
  let b := f i
  have hi : i ≤ P.d p (g*p) := by unfold i; omega
  have ha : P.d p b = i := by
    have h := hs 0 i (by omega) hi
    rwa [h₀,Nat.sub_zero] at h
  have hb : P.d b (g*p) = P.d p (g*p)-i := by
    have h := hs i _ hi le_rfl
    rwa [h₁] at h
  have hh := P.hyper.four p (g*p) b (g*b)
  rw [P.left,P.hyper.symm (g*p) b] at hh
  have ht := P.hyper.four p (g*b) (g*p) (g*(g*p))
  rw [P.left g p (g*p),P.left g b (g*p),P.left g b p,P.hyper.symm b p] at ht
  have hv := hm b
  have hw := hm p
  unfold i at ha hb
  have hk := P.pos
  rcases le_total (P.d p b + P.d p b) (P.d p (g*b) + P.d b (g*p)) with he|he
  · rw [max_eq_right he] at hh
    rcases le_total (P.d p (g*p) + P.d b (g*p)) (P.d p (g*(g*p)) + P.d p b) with h'|h'
    · rw [max_eq_right h'] at ht
      omega
    · rw [max_eq_left h'] at ht
      omega
  · rw [max_eq_left he] at hh
    omega

theorem long_cross (hl : 20*P.k < l) (hm : ∀ t, l ≤ P.d t (g*t))
    (hp : P.d p (g*p) ≤ l+4*P.k) (q : G) :
    l + P.d p q ≤ max (P.d q (g*p)) (P.d p (g*q)) + 11*P.k := by
  have h := P.double_move hl hm hp
  have hf := P.hyper.four (g⁻¹*p) (g*p) p q
  have hv (t : G) : P.d (g⁻¹*p) t = P.d p (g*t) := by
    rw [← P.left g (g⁻¹*p),mul_inv_cancel_left]
  rw [hv,hv,hv,P.hyper.symm (g*p) p,P.hyper.symm (g*p) q] at hf
  omega

theorem no_period (hg : g ∉ P.kernelGroup) (hm : P.d y (g*y) = P.d x (g*x))
    (hmin : ∀ u : G, u*g⁻¹ ∈ P.kernelGroup → ∀ v, P.d x (g*x) ≤ P.d v (u*v))
    (hs : P.Shorten x y) : False := by
  obtain ⟨C,r,hr,ha,hb⟩ := hs
  have hk := P.pos
  have hA := P.scale
  have he : 3*P.k < P.spanAt C x y := by omega
  have he' : 3*P.k < P.spanAt C y x := by rwa [P.flip]
  let p := P.proj C x
  let q := P.proj C y
  change P.A*P.k ≤ P.d p q + 20000*P.k at ha
  have h₁ : P.d p (g*p) ≤ P.d x (g*x)+4*P.k := P.endpoint_move (P.excess he) hm
  have h₂ : P.d q (g*q) ≤ P.d x (g*x)+4*P.k := by
    have := P.endpoint_move (P.excess he') hm.symm
    rwa [hm] at this
  have hn : g • C ≠ C := fun h => hg (P.rotation h)
  obtain ⟨h₃,h₄⟩ := P.cross_sum (P.lands C x) (P.lands C y) hn
  change P.d q (g*p) + P.d p (g*q) ≤ P.d p (g*p) + P.d q (g*q) + 102*P.k at h₃
  change 2*P.d p q ≤ P.d p (g*p) + P.d q (g*q) + 102*P.k at h₄
  have hl : 20*P.k < P.d x (g*x) := by omega
  have h₅ := P.long_cross hl (hmin g (by rw [mul_inv_cancel]; exact P.kernelGroup.one_mem)) h₁ q
  have h₇ := hmin (r*g) (by
    rw [mul_inv_cancel_right]
    exact P.rotation hr) p
  rw [mul_assoc] at h₇
  have h₉ := P.hyper.tri p (r*q) (r*(g*p))
  rw [P.left] at h₉
  have h₁₀ := P.hyper.tri p (g*q) (g*(r⁻¹*p))
  have hv := P.comm r C y
  rw [hr] at hv
  unfold spanAt at hb
  rw [hv] at hb
  change P.d p (r*q) ≤ _ at hb
  have ht := hmin (g*r⁻¹) (P.normal.conj_mem _ (P.kernelGroup.inv_mem (P.rotation hr)) g) p
  rw [mul_assoc] at ht
  rw [P.left g q,← P.left r q,mul_inv_cancel_left,P.hyper.symm (r*q) p] at h₁₀
  omega

theorem roots (h : P.Reduction) (ht : ∀ g : G, ∀ n : ℕ, 0 < n → g^n = 1 → g = 1) :
    P.RootFree := by
  let _ := P.normal
  let f := QuotientGroup.mk' P.kernelGroup
  have ker (g : G) : f g = 1 ↔ g ∈ P.kernelGroup := QuotientGroup.eq_one_iff _
  intro a n hn ha
  by_contra hne
  let T := {l : ℕ | ∃ g : G, f g = f a ∧ ∃ x, P.d x (g*x) = l}
  have hh : T.Nonempty := ⟨_,a,rfl,1,rfl⟩
  obtain ⟨g,hg,x,hx⟩ := Nat.sInf_mem hh
  have hgn : g^n ∈ P.kernelGroup := by
    rw [← ker,map_pow,hg,← map_pow]
    exact (ker _).mpr ha
  have hge : g ∉ P.kernelGroup := fun he => hne ((ker _).mp (hg.symm.trans ((ker _).mpr he)))
  have hu : x ≠ g^n*x := by
    intro he
    have h₀ : g^n = 1 := mul_right_cancel (he.symm.trans (one_mul x).symm)
    exact hge (by rw [ht g n hn h₀]; exact P.kernelGroup.one_mem)
  apply P.no_period hge (y := g^n*x) _ _ (h x _ hgn hu)
  · rw [← mul_assoc g (g^n)]
    rw [(Commute.self_pow g n).eq,mul_assoc,P.left]
  · intro u hmem v
    have he := (ker _).mpr hmem
    rw [map_mul,map_inv,mul_inv_eq_one] at he
    rw [hx]
    exact Nat.sInf_le (s := T) ⟨u,he.trans hg,v,rfl⟩

end Walls

namespace Walls
variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I)
  {C : I} {r x y z g : G} {n m : ℕ}

structure Net (E : G → G → ℕ) : Prop where
  self : ∀ x, E x x = 0
  symm : ∀ x y, E x y = E y x
  tri : ∀ x y z, E x z ≤ E x y + E y z
  sep : ∀ x y, E x y = 0 → x = y
  seg : Segments E
  left : ∀ g x y, E (g*x) (g*y) = E x y
  unit : ∀ x y, E x y ≤ 1 ↔ P.Link x y
  upper : ∀ x y, 1000*P.k*E x y ≤ P.d x y + 1000*P.k

inductive Hops (P : Walls G I) : G → G → ℕ → Prop where
  | nil (x : G) : Hops P x x 0
  | cons {x y z : G} {n : ℕ} : P.Link x y → Hops P y z n → Hops P x z (n+1)

theorem cat_hops (h : P.Hops x y n) (h' : P.Hops y z m) : P.Hops x z (n+m) := by
  induction h with
  | nil => rwa [zero_add]
  | cons hh _ ih => rw [Nat.succ_add]; exact .cons hh (ih h')

theorem rev_hops (h : P.Hops x y n) : P.Hops y x n := by
  induction h with
  | nil => exact .nil _
  | @cons a b c i ha _ ih =>
    apply P.cat_hops ih (m := 1)
    apply Hops.cons _ (.nil a)
    rcases ha with ha|⟨C,hc,hd⟩
    · exact .inl (by rwa [P.hyper.symm])
    exact .inr ⟨C,hd,hc⟩

theorem left_hops (h : P.Hops x y n) (g : G) : P.Hops (g*x) (g*y) n := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih =>
    apply Hops.cons _ ih
    rcases ha with ha|⟨C,hc,hd⟩
    · exact .inl (by rwa [P.left])
    exact .inr ⟨_,P.trans _ _ _ hc,P.trans _ _ _ hd⟩

theorem cut (h : n ≤ P.d x y) : ∃ z, P.d x z = n ∧ P.d x y = n+P.d z y := by
  obtain ⟨f,h₀,h₁,hs⟩ := P.seg x y
  have h₂ := hs 0 n (by omega) h
  have h₃ := hs n _ h le_rfl
  rw [h₀] at h₂
  rw [h₁] at h₃
  exact ⟨f n,by omega,by omega⟩

theorem finite_hops (x y : G) :
    ∃ n, P.Hops x y n ∧ 1000*P.k*n ≤ P.d x y + 1000*P.k := by
  have hk := P.pos
  induction hn : P.d x y using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : n ≤ 1000*P.k
    · exact ⟨1,.cons (.inl (hn.le.trans h)) (.nil _),by rw [mul_one]; omega⟩
    obtain ⟨z,hz,he⟩ := P.cut (show 1000*P.k ≤ P.d x y by omega)
    obtain ⟨m,hm,h₁⟩ := ih (P.d z y) (by omega) z rfl
    exact ⟨m+1,.cons (.inl hz.le) hm,by rw [Nat.mul_succ]; omega⟩

theorem make_net : ∃ E, P.Net E := by
  let E (x y : G) := sInf {n | P.Hops x y n}
  have path (x y : G) : P.Hops x y (E x y) := by
    obtain ⟨n,hn,_⟩ := P.finite_hops x y
    exact Nat.sInf_mem (s := {i | P.Hops x y i}) ⟨_,hn⟩
  have le {x y : G} {n : ℕ} (h : P.Hops x y n) : E x y ≤ n := Nat.sInf_le (s := {i | P.Hops x y i}) h
  have self (x : G) : E x x = 0 := Nat.eq_zero_of_le_zero (le (.nil x))
  have sep (x y : G) (he : E x y = 0) : x = y := by
    have hh := path x y
    rw [he] at hh
    cases hh
    rfl
  have tri (x y z : G) : E x z ≤ E x y + E y z := le (P.cat_hops (path x y) (path y z))
  have first (x y : G) (h : 1 ≤ E x y) :
      ∃ z, P.Link x z ∧ E x z = 1 ∧ E x y = 1+E z y := by
    generalize he : E x y = n at h
    have hh := path x y
    rw [he] at hh
    have split : ∃ b i, P.Link x b ∧ P.Hops b y i ∧ n = i+1 := by
      cases hh with
      | nil => omega
      | cons hl ht => exact ⟨_,_,hl,ht,rfl⟩
    obtain ⟨b,i,hl,ht,hi⟩ := split
    have h₁ : E x b ≤ 1 := le (.cons hl (.nil b))
    have h₂ := le ht
    have h₃ := tri x b y
    exact ⟨b,hl,by omega,by omega⟩
  refine ⟨E,self,fun x y => le_antisymm (le (P.rev_hops (path y x)))
    (le (P.rev_hops (path x y))),tri,sep,segments_of_cuts sep self tri ?_,?_,?_,?_⟩
  · intro x y h
    obtain ⟨z,_,hz⟩ := first x y h
    exact ⟨z,hz⟩
  · intro g x y
    refine le_antisymm (le (P.left_hops (path x y) g)) ?_
    have := P.left_hops (path (g*x) (g*y)) g⁻¹
    rw [inv_mul_cancel_left,inv_mul_cancel_left] at this
    exact le this
  · intro x y
    constructor
    · intro h
      by_cases hh : E x y = 0
      · rw [sep x y hh]; exact .inl (by rw [P.hyper.self]; omega)
      obtain ⟨z,hl,_,he⟩ := first x y (by omega)
      rwa [sep z y (by omega)] at hl
    · exact fun h => le (.cons h (.nil y))
  · intro x y
    obtain ⟨n,hn,hh⟩ := P.finite_hops x y
    exact (Nat.mul_le_mul_left _ (le hn)).trans hh

end Walls

namespace Walls.Net
variable {G I : Type} [Group G] [MulAction G I] {P : Walls G I}
  {E : G → G → ℕ} (h : P.Net E) {x y z p : G} {n m t i j : ℕ} {f : ℕ → G}

include h

theorem close (hp : P.d x p + P.d p y ≤ P.d x y + 3*P.k) :
    ∃ u, P.d x u + P.d u y = P.d x y ∧ E p u ≤ 1 := by
  by_cases he : P.d x p ≤ P.d x y
  · obtain ⟨u,hu,hr⟩ := P.cut he
    have hf := P.hyper.four x y p u
    rw [P.hyper.symm y u,P.hyper.symm y p] at hf
    exact ⟨u,by omega,(h.unit _ _).mpr (.inl (by omega))⟩
  · exact ⟨y,by rw [P.hyper.self,add_zero],(h.unit _ _).mpr (.inl (by omega))⟩

theorem slim (hp : P.d x p + P.d p y = P.d x y) (z : G) :
    ∃ u, E p u ≤ 1 ∧ (P.d x u + P.d u z = P.d x z ∨ P.d z u + P.d u y = P.d z y) := by
  have hf := P.hyper.four x y p z
  rw [P.hyper.symm y p,P.hyper.symm y z,P.hyper.symm p z] at hf
  by_cases he : P.d x p + P.d p z ≤ P.d x z + 3*P.k
  · obtain ⟨u,hu,hw⟩ := h.close he
    exact ⟨u,hw,.inl hu⟩
  rw [P.hyper.symm p z] at he
  obtain ⟨u,hu,hw⟩ := h.close (show P.d z p + P.d p y ≤ P.d z y + 3*P.k by omega)
  exact ⟨u,hw,.inr hu⟩

theorem base_close (hp : P.d x p + P.d p y = P.d x y) (hh : E x y ≤ 1) :
    E p x ≤ 3 := by
  rcases (h.unit _ _).mp hh with h₁|⟨C,hx,hy⟩
  · have ht := (h.unit p x).mpr (.inl (by rw [P.hyper.symm]; omega))
    omega
  obtain ⟨w,hw,he⟩ := P.convex C _ hx _ hy _ hp.le
  have h₁ := (h.unit p w).mpr (.inl (by omega))
  have h₂ := (h.unit w x).mpr (.inr ⟨C,hw,hx⟩)
  have := h.tri p w x
  omega

theorem halve (hs : Segment E f n) (hi : i ≤ j) (hj : j ≤ n) (ht : j-i ≤ 2^t)
    (hp : P.d (f i) p + P.d p (f j) = P.d (f i) (f j)) :
    ∃ a ≤ n, E p (f a) ≤ t+3 := by
  induction t generalizing i j p with
  | zero =>
    rw [pow_zero] at ht
    exact ⟨i,hi.trans hj,h.base_close hp ((hs i j hi hj).le.trans ht)⟩
  | succ t ih =>
    rw [pow_succ] at ht
    let b := (i+j)/2
    have hb : i ≤ b := by unfold b; omega
    have hb' : b ≤ j := by unfold b; omega
    obtain ⟨u,hu,he⟩ := h.slim hp (f b)
    have ha : ∃ a ≤ n, E u (f a) ≤ t+3 := by
      rcases he with he|he
      · exact ih hb (hb'.trans hj) (by unfold b; omega) he
      exact ih hb' hj (by unfold b; omega) he
    obtain ⟨a,ha,hw⟩ := ha
    have := h.tri p u (f a)
    exact ⟨a,ha,by omega⟩

theorem on_segment (hs : Segment E f n) (hi : i ≤ n) (hj : j ≤ n)
    (ht : E (f i) (f j) ≤ 2^t) (hp : P.d (f i) p + P.d p (f j) = P.d (f i) (f j)) :
    ∃ a ≤ n, E p (f a) ≤ t+3 := by
  rcases le_total i j with h₁|h₁
  · rw [hs _ _ h₁ hj] at ht
    exact h.halve hs h₁ hj ht hp
  rw [h.symm,hs _ _ h₁ hi] at ht
  rw [P.hyper.symm (f i) p,P.hyper.symm p (f j),add_comm,P.hyper.symm (f i) (f j)] at hp
  exact h.halve hs h₁ hi ht hp

theorem around (hp : P.d x p + P.d p y = P.d x y) (ht : E x y ≤ 2^t) :
    E p x ≤ E x y + (t+3) := by
  obtain ⟨f,h₀,h₁,hs⟩ := h.seg x y
  obtain ⟨a,ha,hh⟩ := h.halve hs (Nat.zero_le (E x y)) le_rfl (t := t)
    (by rwa [Nat.sub_zero]) (p := p) (by rw [h₀,h₁]; exact hp)
  have hv := hs 0 a (by omega) ha
  rw [h₀,h.symm] at hv
  have := h.tri p (f a) x
  omega

end Walls.Net

namespace Walls.Net
variable {G I : Type} [Group G] [MulAction G I] {P : Walls G I}
  {E : G → G → ℕ} (h : P.Net E) {x y z p : G} {n R t i j : ℕ} {f : ℕ → G}

include h

theorem radius (p x : G) (R : ℕ) : ∃ u, P.d p u + P.d u x = P.d p x ∧
    E p u ≤ 2*R ∧ (u = x ∨ E p u = 2*R) := by
  by_cases he : E p x ≤ 2*R
  · exact ⟨x,by rw [P.hyper.self,add_zero],he,.inl rfl⟩
  obtain ⟨f,h₀,h₁,hs⟩ := P.seg p x
  have ex : ∃ i, 2*R ≤ E p (f i) := ⟨P.d p x,by rw [h₁]; omega⟩
  let i := Nat.find ex
  have hi : i ≤ P.d p x := Nat.find_min' ex (by rw [h₁]; omega)
  have ha := hs 0 i (by omega) hi
  have hb := hs i _ hi le_rfl
  rw [h₀] at ha
  rw [h₁] at hb
  have hh : 2*R ≤ E p (f i) := Nat.find_spec ex
  have hu : E p (f i) ≤ 2*R := by
    by_cases hz : i = 0
    · rw [hz,h₀,h.self]; omega
    have h₂ : ¬ 2*R ≤ E p (f (i-1)) := Nat.find_min ex (show i-1 < i by omega)
    have h₃ := hs (i-1) i (by omega) hi
    have h₄ := P.pos
    have h₅ := (h.unit (f (i-1)) (f i)).mpr (.inl (by omega))
    have := h.tri p (f (i-1)) (f i)
    omega
  exact ⟨f i,by omega,hu,.inr (le_antisymm hu hh)⟩

theorem connector {u a : G} (ht : R ≤ 2^t) (ht' : t+5 < R)
    (he : P.d u z + P.d z a = P.d u a) (hz : E p z ≤ 2)
    (hu : E u a ≤ R) (ha : R ≤ E p a) (hc : u = a ∨ E p u = 2*R) : False := by
  have hh := h.around he (hu.trans ht)
  have := h.tri p z u
  rcases hc with rfl|hh'
  · rw [h.self] at hh; omega
  omega

theorem lower_radius (hs : Segment E f n) (h₀ : f 0 = x) (h₁ : f n = y)
    (hr : 20 ≤ R)
    (hall : ∀ q, P.d x q + P.d q y = P.d x y → ∃ i ≤ n, E q (f i) ≤ R)
    (hp : P.d x p + P.d p y = P.d x y) : ∃ i ≤ n, E p (f i) ≤ R-1 := by
  by_contra! hh
  have high (i : ℕ) (hi : i ≤ n) : R ≤ E p (f i) := by have := hh i hi; omega
  let t := R-6
  have ht : 6*R ≤ 2^t := by
    apply le_trans _ (quadratic_exp (show 4 ≤ t by unfold t; omega))
    have hu : 14 ≤ t := by unfold t; omega
    have hv := Nat.mul_le_mul_right t hu
    unfold t at *
    omega
  have ht' : t+5 < R := by unfold t; omega
  obtain ⟨u,hu,hpu,hu'⟩ := h.radius p x R
  obtain ⟨v,hv,hpv,hv'⟩ := h.radius p y R
  rw [P.hyper.symm u x,P.hyper.symm p x,P.hyper.symm p u] at hu
  have h₂ := P.hyper.tri x u y
  have h₃ := P.hyper.tri u p y
  have h₄ := P.hyper.tri x p v
  have h₅ := P.hyper.tri x v y
  have h₆ := P.hyper.tri u v y
  have h₇ := P.hyper.tri u p v
  have hp' : P.d u p + P.d p v = P.d u v := by omega
  have left : ∃ i ≤ n, E u (f i) ≤ R ∧ (u = f i ∨ E p u = 2*R) := by
    rcases hu' with he|he
    · exact ⟨0,by omega,by rw [h₀,he,h.self]; omega,.inl (he.trans h₀.symm)⟩
    obtain ⟨i,hi,hh⟩ := hall u (by omega)
    exact ⟨i,hi,hh,.inr he⟩
  have right : ∃ j ≤ n, E v (f j) ≤ R ∧ (v = f j ∨ E p v = 2*R) := by
    rcases hv' with he|he
    · exact ⟨n,le_rfl,by rw [h₁,he,h.self]; omega,.inl (he.trans h₁.symm)⟩
    obtain ⟨j,hj,hh⟩ := hall v (by omega)
    exact ⟨j,hj,hh,.inr he⟩
  obtain ⟨i,hi,hi₁,hi₂⟩ := left
  obtain ⟨j,hj,hj₁,hj₂⟩ := right
  obtain ⟨a,ha,h₈|h₈⟩ := h.slim hp' (f i)
  · exact h.connector (by omega : R ≤ 2^t) ht' h₈ (by omega : E p a ≤ 2) hi₁ (high i hi) hi₂
  obtain ⟨b,hb,h₉⟩ := h.slim h₈ (f j)
  have hpb : E p b ≤ 2 := (h.tri _ a _).trans (by omega)
  rcases h₉ with h₉|h₉
  · have h₁₀ := h.tri (f i) u (f j)
    have h₁₁ := h.tri u p (f j)
    have h₁₂ := h.tri p v (f j)
    rw [h.symm (f i) u] at h₁₀
    rw [h.symm u p] at h₁₁
    obtain ⟨m,hm,he⟩ := h.on_segment hs hi hj (by omega : E (f i) (f j) ≤ 2^t) h₉
    have := h.tri p b (f m)
    have := high m hm
    omega
  rw [P.hyper.symm (f j) b,P.hyper.symm b v,add_comm,P.hyper.symm (f j) v] at h₉
  exact h.connector (by omega : R ≤ 2^t) ht' h₉ hpb hj₁ (high j hj) hj₂

theorem near (hs : Segment E f n) (h₀ : f 0 = x) (h₁ : f n = y)
    (hp : P.d x p + P.d p y = P.d x y) : ∃ i ≤ n, E p (f i) ≤ 19 := by
  have aux (R : ℕ) :
      (∀ q, P.d x q + P.d q y = P.d x y → ∃ i ≤ n, E q (f i) ≤ R) →
      ∃ i ≤ n, E p (f i) ≤ 19 := by
    induction R with
    | zero =>
      intro hall
      obtain ⟨i,hi,hh⟩ := hall p hp
      exact ⟨i,hi,by omega⟩
    | succ R ih =>
      intro hall
      by_cases hr : 20 ≤ R+1
      · exact ih (fun q hq => h.lower_radius hs h₀ h₁ hr hall hq)
      obtain ⟨i,hi,hh⟩ := hall p hp
      exact ⟨i,hi,by omega⟩
  apply aux (P.d x y + 1000*P.k)
  intro q hq
  refine ⟨0,by omega,?_⟩
  rw [h₀,h.symm]
  have := h.upper x q
  have hk := P.pos
  have := Nat.le_mul_of_pos_left (E x q) (by omega : 0 < 1000*P.k)
  omega

end Walls.Net

namespace Walls.Net
variable {G I : Type} [Group G] [MulAction G I] {P : Walls G I}
  {E : G → G → ℕ} (h : P.Net E) {x y z p : G} {n R t i j : ℕ} {f : ℕ → G}

include h

theorem detour (hp : P.d x p + P.d p y = P.d x y) :
    E x p + E p y ≤ E x y + 38 := by
  obtain ⟨f,h₀,h₁,hs⟩ := h.seg x y
  obtain ⟨i,hi,hh⟩ := h.near hs h₀ h₁ hp
  have ha := hs 0 i (by omega) hi
  have hb := hs i _ hi le_rfl
  rw [h₀] at ha
  rw [h₁] at hb
  have ht := h.tri x (f i) p
  have hu := h.tri p (f i) y
  rw [h.symm (f i) p] at ht
  omega

theorem side (hp : P.d x p + P.d p y = P.d x y) (z : G) :
    E x p + E p z ≤ E x z + 40 ∨ E y p + E p z ≤ E y z + 40 := by
  obtain ⟨a,ha,he⟩ := h.slim hp z
  have h₁ := h.tri p a z
  have h₂ := h.tri x a p
  have h₃ := h.tri y a p
  rw [h.symm a p] at h₂ h₃
  rcases he with he|he
  · have := h.detour he
    omega
  have hd := h.detour he
  rw [h.symm z a,h.symm a y,h.symm z y] at hd
  omega

theorem hyper : NatFour E 82 := by
  refine ⟨h.self,h.symm,h.tri,?_⟩
  intro x y z w
  obtain ⟨f,h₀,h₁,hs⟩ := P.seg x y
  have either (i : ℕ) (hi : i ≤ P.d x y) (u : G) :
      E x (f i) + E (f i) u ≤ E x u + 40 ∨ E y (f i) + E (f i) u ≤ E y u + 40 := by
    have ha := hs 0 i (by omega) hi
    have hb := hs i _ hi le_rfl
    rw [h₀] at ha
    rw [h₁] at hb
    exact h.side (by omega) u
  have ex : ∃ i, i ≤ P.d x y ∧ E y (f i) + E (f i) z ≤ E y z + 40 :=
    ⟨_,le_rfl,by rw [h₁,h.self]; omega⟩
  let i := Nat.find ex
  have hi : i ≤ P.d x y := (Nat.find_spec ex).1
  have hy : E y (f i) + E (f i) z ≤ E y z + 40 := (Nat.find_spec ex).2
  have hx : E x (f i) + E (f i) z ≤ E x z + 42 := by
    by_cases hz : i = 0
    · rw [hz,h₀,h.self]; omega
    have hn : ¬ E y (f (i-1)) + E (f (i-1)) z ≤ E y z + 40 :=
      fun hh => Nat.find_min ex (show i-1 < i by omega) ⟨by omega,hh⟩
    have hh := (either (i-1) (by omega) z).resolve_right hn
    have ha := hs (i-1) i (by omega) hi
    have hk := P.pos
    have hb := (h.unit (f (i-1)) (f i)).mpr (.inl (by omega))
    have h₅ := h.tri x (f (i-1)) (f i)
    have h₆ := h.tri (f i) (f (i-1)) z
    rw [h.symm (f i) (f (i-1))] at h₆
    omega
  have h₅ := h.tri z (f i) w
  rw [h.symm z (f i)] at h₅
  have h₆ := h.tri x (f i) y
  rw [h.symm (f i) y] at h₆
  have h₇ := either i hi w
  omega

end Walls.Net

namespace Walls.Net
variable {G I : Type} [Group G] [MulAction G I] {P : Walls G I}
  {E : G → G → ℕ} (h : P.Net E) {x y z p : G} {n i j : ℕ} {f : ℕ → G} {C : I}

include h

theorem visits (hs : Segment E f n) (hl : 3*P.k < P.spanAt C (f 0) (f n)) :
    ∃ i ≤ n, ∃ a ∈ P.face C, E (f i) a ≤ 22 := by
  obtain ⟨u,hu,hh⟩ := h.close (P.excess hl)
  obtain ⟨i,hi,he⟩ := h.near hs rfl rfl hu
  have ht := h.tri (f i) u (P.proj C (f 0))
  rw [h.symm (f i) u,h.symm u (P.proj C (f 0))] at ht
  exact ⟨_,hi,_,P.lands C (f 0),by omega⟩

theorem first_visit (hs : Segment E f n) (hl : 3*P.k < P.spanAt C (f 0) (f n))
    (hb : ∀ i j, i ≤ n → j ≤ n → P.spanAt C (f i) (f j) ≤ 1003*P.k*E (f i) (f j)) :
    ∃ i ≤ n, (∃ a ∈ P.face C, E (f i) a ≤ 22) ∧ P.spanAt C (f 0) (f i) ≤ 1006*P.k := by
  classical
  have ex := h.visits hs hl
  let i := Nat.find ex
  have hi : i ≤ n := (Nat.find_spec ex).1
  refine ⟨i,hi,(Nat.find_spec ex).2,?_⟩
  by_cases he : i = 0
  · rw [he,spanAt,P.hyper.self]; omega
  have hn : P.spanAt C (f 0) (f (i-1)) ≤ 3*P.k := by
    by_contra! ha
    obtain ⟨j,hj,hh⟩ := h.visits (n := i-1) (f := f)
      (fun a b hab hb => hs a b hab (by omega)) ha
    exact Nat.find_min ex (show j < i by omega) ⟨by omega,hh⟩
  have ht := hb (i-1) i (by omega) hi
  rw [hs _ _ (by omega) hi,show i-(i-1) = 1 by omega,mul_one] at ht
  have := P.add C (f 0) (f (i-1)) (f i)
  omega

theorem avoid (hs : Segment E f n) (ha : ∀ i < n, f i ∈ P.face C → f (i+1) ∉ P.face C)
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    P.spanAt C (f i) (f j) ≤ 1003*P.k*E (f i) (f j) := by
  have aux (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
      P.spanAt C (f a) (f b) ≤ 1003*P.k*E (f a) (f b) := by
    induction b, hab using Nat.le_induction with
    | base => rw [spanAt,P.hyper.self]; omega
    | succ b hab ih =>
      have hh := ih (by omega)
      have he := hs b (b+1) (by omega) hb
      have hl : P.spanAt C (f b) (f (b+1)) ≤ 1003*P.k := by
        rcases (h.unit (f b) (f (b+1))).mp (by omega) with h₁|⟨D,h₁,h₂⟩
        · have := P.lip C (f b) (f (b+1))
          omega
        by_cases hd : C = D
        · subst D; exact (ha b hb h₁ h₂).elim
        have hu : P.spanAt C (f b) (f (b+1)) ≤ 50*P.k := P.small C D hd _ h₁ _ h₂
        omega
      rw [hs a b hab (by omega)] at hh
      rw [hs a (b+1) (by omega) hb,show b+1-a = (b-a)+1 by omega,Nat.mul_succ]
      have := P.add C (f a) (f b) (f (b+1))
      omega
  rcases le_total i j with h₁|h₁
  · exact aux i j h₁ hj
  rw [P.flip,h.symm]
  exact aux j i h₁ hi

theorem hit (hs : Segment E f n) (hl : 1000000*P.k < P.spanAt C (f 0) (f n)) :
    ∃ i < n, f i ∈ P.face C ∧ f (i+1) ∈ P.face C := by
  by_contra! ha
  have hb := h.avoid hs ha
  obtain ⟨i,hi,⟨u,hu,h₁⟩,h₂⟩ := h.first_visit hs (C := C) (by omega) hb
  let g := fun j => f (n-j)
  have hg : Segment E g n := by
    intro a b hab hn
    unfold g
    rw [h.symm,hs _ _ (by omega) (by omega)]
    omega
  have ht : 3*P.k < P.spanAt C (g 0) (g n) := by
    unfold g
    rw [Nat.sub_zero,Nat.sub_self,P.flip]
    omega
  obtain ⟨j,hj,⟨v,hv,h₃⟩,h₄⟩ := h.first_visit hg ht
    (fun a b _ _ => hb _ _ (Nat.sub_le _ _) (Nat.sub_le _ _))
  have h₅ := (h.unit u v).mpr (.inr ⟨C,hu,hv⟩)
  have h₆ := h.tri (f i) u (g j)
  have h₇ := h.tri u v (g j)
  rw [h.symm v (g j)] at h₇
  have he : E (f i) (g j) ≤ 45 := by omega
  have h₈ : P.spanAt C (f i) (g j) ≤ 1003*P.k*45 :=
    (hb i (n-j) hi (by omega)).trans (Nat.mul_le_mul_left _ he)
  have h₉ := P.add C (f 0) (f i) (f n)
  have h₁₀ := P.add C (f i) (g j) (f n)
  rw [show g 0 = f n by simp [g],P.flip] at h₄
  omega

theorem rotate (C : I) (x y : G) (hl : 1000000*P.k < P.spanAt C x y)
    (r : G) (hr : r • C = C) : E x (r*y) ≤ E x y := by
  obtain ⟨f,h₀,h₁,hs⟩ := h.seg x y
  obtain ⟨i,hi,ha,hb⟩ := h.hit hs (C := C) (by rwa [h₀,h₁])
  have h₂ := (h.unit (f i) (r*f (i+1))).mpr (.inr ⟨C,ha,P.turn_face hr hb⟩)
  have h₃ := h.tri x (f i) (r*y)
  have h₄ := h.tri (f i) (r*f (i+1)) (r*y)
  rw [h.left] at h₄
  have h₅ := hs 0 i (by omega) (by omega)
  have h₆ := hs (i+1) _ hi le_rfl
  rw [h₀] at h₅
  rw [h₁] at h₆
  omega

end Walls.Net

theorem Walls.electrify {G I : Type} [Group G] [MulAction G I] (P : Walls G I) :
    ∃ E, P.Electric E := by
  obtain ⟨E,h⟩ := P.make_net
  exact ⟨E,h.hyper,h.seg,h.sep,h.left,h.unit,h.upper,h.rotate⟩

namespace Walls
variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I)
  {E : G → G → ℕ} {x y z a b c : G}

noncomputable def cost (E : G → G → ℕ) (x y : G) :=
  sInf {n | ∃ g ∈ P.kernelGroup, E x (g*y) = n}

theorem realize (E : G → G → ℕ) (x y : G) :
    ∃ g ∈ P.kernelGroup, E x (g*y) = P.cost E x y :=
  Nat.sInf_mem (s := {n | ∃ g ∈ P.kernelGroup, E x (g*y) = n})
    ⟨_,1,P.kernelGroup.one_mem,rfl⟩

theorem cost_le (E : G → G → ℕ) {a : G} (ha : a ∈ P.kernelGroup) (x y : G) :
    P.cost E x y ≤ E x (a*y) :=
  Nat.sInf_le (s := {n | ∃ g ∈ P.kernelGroup, E x (g*y) = n}) ⟨a,ha,rfl⟩

theorem cost_bound (E : G → G → ℕ) (x y : G) :
    P.cost E x y ≤ E x y := by simpa only [one_mul] using P.cost_le E P.kernelGroup.one_mem x y

def LoopLift (E : G → G → ℕ) (x y z w d : G) : Prop :=
  ∃ a ∈ P.kernelGroup, ∃ b ∈ P.kernelGroup, ∃ c ∈ P.kernelGroup,
    E x (a*y) ≤ P.cost E x y ∧ E (a*y) (b*z) ≤ P.cost E y z ∧
    E (b*z) (c*w) ≤ P.cost E z w ∧ E (c*w) (d*x) ≤ P.cost E w x

namespace Electric
variable {P : Walls G I} (h : P.Electric E)
include h

theorem lift_bound (ha : a ∈ P.kernelGroup) (hb : b ∈ P.kernelGroup) (x y : G) :
    P.cost E x y ≤ E (a*x) (b*y) := by
  have := P.cost_le E (P.kernelGroup.mul_mem (P.kernelGroup.inv_mem ha) hb) x y
  rwa [mul_assoc,← h.left a x,mul_inv_cancel_left] at this

theorem extend (ha : a ∈ P.kernelGroup) (x y : G) :
    ∃ b ∈ P.kernelGroup, E (a*x) (b*y) = P.cost E x y := by
  obtain ⟨g,hg,hg'⟩ := P.realize E x y
  exact ⟨a*g,P.kernelGroup.mul_mem ha hg,by rw [mul_assoc,h.left,hg']⟩

theorem cost_symm (x y : G) : P.cost E x y = P.cost E y x := by
  have le (u v : G) : P.cost E u v ≤ P.cost E v u := by
    obtain ⟨g,hg,hh⟩ := P.realize E v u
    have := h.lift_bound hg P.kernelGroup.one_mem u v
    rwa [one_mul,h.four.symm,hh] at this
  exact le_antisymm (le x y) (le y x)

theorem cost_tri (x y z : G) : P.cost E x z ≤ P.cost E x y + P.cost E y z := by
  obtain ⟨a,ha,hh⟩ := P.realize E x y
  obtain ⟨b,hb,he⟩ := h.extend ha y z
  exact (P.cost_le E hb x z).trans ((h.four.tri _ (a*y) _).trans (by rw [hh,he]))

theorem best_lift (x y z w : G) :
    ∃ d ∈ P.kernelGroup, P.LoopLift E x y z w d ∧
      ∀ e ∈ P.kernelGroup, P.LoopLift E x y z w e → P.d x (d*x) ≤ P.d x (e*x) := by
  let T := {n | ∃ d ∈ P.kernelGroup, P.LoopLift E x y z w d ∧ P.d x (d*x) = n}
  have ht : T.Nonempty := by
    obtain ⟨a,ha,h₁⟩ := P.realize E x y
    obtain ⟨b,hb,h₂⟩ := h.extend ha y z
    obtain ⟨c,hc,h₃⟩ := h.extend hb z w
    obtain ⟨d,hd,h₄⟩ := h.extend hc w x
    exact ⟨_,d,hd,⟨a,ha,b,hb,c,hc,h₁.le,h₂.le,h₃.le,h₄.le⟩,rfl⟩
  obtain ⟨d,hd,hh,he⟩ := Nat.sInf_mem ht
  exact ⟨d,hd,hh,fun e he' hp => he.le.trans (Nat.sInf_le (s := T) ⟨e,he',hp,rfl⟩)⟩

end Electric
end Walls

namespace Walls.Electric
variable {G I : Type} [Group G] [MulAction G I] {P : Walls G I}
  {E : G → G → ℕ} (h : P.Electric E) {x y z w d r : G} {C : I}

include h

theorem turn_loop (hl : P.LoopLift E x y z w d) (hr : r • C = C)
    (ha : P.A*P.k ≤ P.spanAt C x (d*x) + 20000*P.k) :
    P.LoopLift E x y z w (r*d) := by
  obtain ⟨a,hA,b,hB,c,hC,h₁,h₂,h₃,h₄⟩ := hl
  have hm := P.rotation hr
  have ma := P.kernelGroup.mul_mem hm hA
  have mb := P.kernelGroup.mul_mem hm hB
  have mc := P.kernelGroup.mul_mem hm hC
  by_cases e₁ : 1000000*P.k < P.spanAt C x (a*y)
  · refine ⟨_,ma,_,mb,_,mc,?_⟩
    simp only [mul_assoc,h.left]
    exact ⟨(h.rotate _ _ _ e₁ r hr).trans h₁,h₂,h₃,h₄⟩
  by_cases e₂ : 1000000*P.k < P.spanAt C (a*y) (b*z)
  · refine ⟨_,hA,_,mb,_,mc,h₁,?_⟩
    simp only [mul_assoc,h.left]
    exact ⟨(h.rotate _ _ _ e₂ r hr).trans h₂,h₃,h₄⟩
  by_cases e₃ : 1000000*P.k < P.spanAt C (b*z) (c*w)
  · refine ⟨_,hA,_,hB,_,mc,h₁,h₂,?_⟩
    simp only [mul_assoc,h.left]
    exact ⟨(h.rotate _ _ _ e₃ r hr).trans h₃,h₄⟩
  have e₄ : 1000000*P.k < P.spanAt C (c*w) (d*x) := by
    have ht := P.add C x (a*y) (d*x)
    have hu := P.add C (a*y) (b*z) (d*x)
    have hv := P.add C (b*z) (c*w) (d*x)
    have hk := P.pos
    have hh := P.scale
    omega
  exact ⟨a,hA,b,hB,c,hC,h₁,h₂,h₃,by rw [mul_assoc]; exact (h.rotate _ _ _ e₄ r hr).trans h₄⟩

theorem four_cost (hs : P.Reduction) : NatFour (P.cost E) 82 := by
  refine ⟨fun a => Nat.eq_zero_of_le_zero ((P.cost_bound E a a).trans (h.four.self a).le),
    h.cost_symm,h.cost_tri,?_⟩
  intro x z y w
  obtain ⟨d,hd,hl,hmin⟩ := h.best_lift x y z w
  have hc : x = d*x := by
    by_contra he
    obtain ⟨C,r,hr,ha,hb⟩ := hs x d hd he
    have ht := hmin _ (P.kernelGroup.mul_mem (P.rotation hr) hd) (h.turn_loop hl hr ha)
    rw [mul_assoc] at ht
    exact (P.decrease hr ha hb).not_ge ht
  obtain ⟨a,hA,b,hB,c,hC,h₁,h₂,h₃,h₄⟩ := hl
  rw [← hc,h.four.symm,h.cost_symm w x] at h₄
  rw [h.four.symm,h.cost_symm y z] at h₂
  have hh := h.four.four x (b*z) (a*y) (c*w)
  have hu := P.cost_le E hB x z
  have hv := h.lift_bound hA hC y w
  omega

theorem local_cost (hs : P.Reduction) (L : ℕ) (ha : 100000000*(L+1) ≤ P.A)
    (hd : P.d x y ≤ 1000*P.k*L) : P.cost E x y = E x y := by
  let T := {n | ∃ g ∈ P.kernelGroup, E x (g*y) = P.cost E x y ∧ P.d y (g*y) = n}
  obtain ⟨a,ha',he⟩ := P.realize E x y
  have ht : T.Nonempty := ⟨_,a,ha',he,rfl⟩
  obtain ⟨g,hg,hg',hh⟩ := Nat.sInf_mem ht
  by_cases hz : y = g*y
  · rwa [← hz,eq_comm] at hg'
  obtain ⟨C,r,hr,hl,hb⟩ := hs y g hg hz
  have hi : 1000000*P.k < P.spanAt C x (g*y) := by
    have h₁ := P.add C y x (g*y)
    rw [P.flip C y x] at h₁
    have h₂ := P.lip C x y
    have h₃ := Nat.mul_le_mul_right P.k ha
    rw [mul_assoc,Nat.succ_mul L P.k,Nat.mul_comm L, mul_add] at h₃
    rw [mul_assoc] at hd
    have := P.pos
    omega
  have hu := P.kernelGroup.mul_mem (P.rotation hr) hg
  have hv : E x (r*g*y) = P.cost E x y := by
    refine le_antisymm ?_ (P.cost_le E hu x y)
    rw [mul_assoc]
    exact (h.rotate C x _ hi _ hr).trans hg'.le
  have hm := hh.le.trans (Nat.sInf_le (s := T) ⟨_,hu,hv,rfl⟩)
  rw [mul_assoc] at hm
  exact ((P.decrease hr hl hb).not_ge hm).elim

end Walls.Electric

namespace Walls
variable {G I : Type} [Group G] [MulAction G I] (P : Walls G I)

theorem descend (h : P.Reduction) {E : G → G → ℕ} (he : P.Electric E)
    (L : ℕ) (ha : 100000000*(L+1) ≤ P.A) : ∃ D, P.Descent L D := by
  have steps (x y : G) (n : ℕ) (hh : E x y = n) :
      ∃ f : ℕ → G, f 0 = x ∧ f n = y ∧ ∀ i < n, P.Link (f i) (f (i+1)) := by
    subst n
    obtain ⟨f,h₀,h₁,hs⟩ := he.seg x y
    refine ⟨f,h₀,h₁,fun i hi => (he.unit _ _).mp ?_⟩
    rw [hs _ _ (by omega) hi]
    omega
  refine ⟨P.cost E,he.four_cost h,?_,?_,?_,?_,?_⟩
  · exact fun x y => (Nat.mul_le_mul_left _ (P.cost_bound E x y)).trans (he.upper x y)
  · intro x y hh
    have ht := P.cost_le E hh y x
    rw [mul_assoc,inv_mul_cancel,mul_one,he.four.self,he.cost_symm] at ht
    omega
  · intro x y hd hz
    exact he.sep _ _ ((he.local_cost h L ha hd).symm.trans hz)
  · intro x y
    obtain ⟨g,hg,hh⟩ := P.realize E x y
    exact ⟨_,hg,steps _ _ _ hh⟩
  exact fun x y hd => steps x y _ (he.local_cost h L ha hd).symm

end Walls

theorem elementary : Intrinsic := by
  intro G I _ _ P ht L ha
  obtain ⟨E,he⟩ := P.electrify
  exact ⟨P.roots P.shortening ht,P.descend P.shortening he L ha⟩

section
variable {G I : Type} {d : G → G → ℕ} {δ b k : ℕ} {F : I → Set G}

structure GateFrame (d : G → G → ℕ) (F : I → Set G) (δ b k : ℕ) : Prop where
  four : NatFour d δ
  seg : Segments d
  gap : 100*δ+100 ≤ b
  tiny : 10000*b ≤ k/1000000
  fill : ∀ C, ∀ x ∈ F C, ∀ y ∈ F C, ∀ z, d x z + d z y ≤ d x y + b →
    ∃ u ∈ F C, d z u ≤ 3*b
  overlap : ∀ C D, C ≠ D → ∀ x ∈ F C, ∀ y ∈ F C, ∀ u ∈ F D, ∀ v ∈ F D,
    d x u ≤ k/1000000 → d y v ≤ k/1000000 → d x y ≤ 20*k

namespace GateFrame
variable (h : GateFrame d F δ b k) {C D : I} {x y u v p q : G}
include h

theorem gate (hp : p ∈ F C) (hn : ∀ w ∈ F C, d x p ≤ d x w) (hu : u ∈ F C) :
    d x p + d p u ≤ d x u + 10*b := by
  have hf := h.four
  have ht := hf.tri x u p
  rw [hf.symm u p] at ht
  by_cases hh : 4*b ≤ d p u
  · obtain ⟨f,h₀,h₁,hs⟩ := h.seg p u
    let z := f (4*b)
    have ha : d p z = 4*b := by
      have := hs 0 _ (by omega) hh
      rwa [h₀,Nat.sub_zero] at this
    have hb : d z u = d p u - 4*b := by
      have := hs _ _ hh le_rfl
      rwa [h₁] at this
    obtain ⟨w,hw,he⟩ := h.fill C _ hp _ hu z (by omega)
    have h₁ := hn w hw
    have h₂ := hf.tri x z w
    have h₃ := hf.four p u x z
    rw [hf.symm p x,hf.symm u z,hf.symm u x] at h₃
    have := h.gap
    omega
  omega

theorem close_face (hu : u ∈ F D) (hv : v ∈ F D) (hp : d u p + d p v ≤ d u v + 30*b) :
    ∃ w ∈ F D, d p w ≤ k/1000000 := by
  have hg := h.gap
  have ht := h.tiny
  by_cases hh : d u p ≤ d u v
  · obtain ⟨f,h₀,h₁,hs⟩ := h.seg u v
    let z := f (d u p)
    have ha : d u z = d u p := by
      have := hs 0 _ (by omega) hh
      rwa [h₀,Nat.sub_zero] at this
    have hb : d z v = d u v - d u p := by
      have := hs _ _ hh le_rfl
      rwa [h₁] at this
    obtain ⟨w,hw,he⟩ := h.fill D _ hu _ hv z (by omega)
    have hf := h.four.four u v p z
    rw [h.four.symm v z,h.four.symm v p] at hf
    have := h.four.tri p z w
    exact ⟨w,hw,by omega⟩
  exact ⟨v,hv,by omega⟩

theorem small (hne : C ≠ D) (hu : u ∈ F D) (hv : v ∈ F D)
    (hp : p ∈ F C) (hn : ∀ w ∈ F C, d u p ≤ d u w)
    (hq : q ∈ F C) (hm : ∀ w ∈ F C, d v q ≤ d v w) : d p q ≤ 50*k := by
  have ht := h.tiny
  have hh := Nat.div_le_self k 1000000
  have hg := h.gap
  by_cases he : 50*k < d p q
  · have ha := h.gate hp hn hq
    have hb := h.gate hq hm hp
    have hf := h.four.four u q v p
    have h₁ := h.four.tri p q v
    have h₂ := h.four.tri u p q
    rw [h.four.symm q p] at hb hf
    rw [h.four.symm q v] at hf h₁
    rw [h.four.symm v p] at hf hb
    obtain ⟨a,ha',ha''⟩ := h.close_face hu hv (p := p) (by omega)
    obtain ⟨c,hc',hc''⟩ := h.close_face hu hv (p := q) (by rw [h.four.symm q v]; omega)
    have := h.overlap C D hne _ hp _ hq _ ha' _ hc' ha'' hc''
    omega
  omega

end GateFrame
end

section
variable {G : Type} [Group G] {H : Subgroup G} {Y : Set G}

def tile (H : Subgroup G) (Y : Set G) (C : G ⧸ H) : Set G :=
  {x | ∃ a : G, (a : G ⧸ H) = C ∧ ∃ u ∈ Y, a*u = x}

theorem tile_mk (a : G) {u : G} (hu : u ∈ Y) : a*u ∈ tile H Y a :=
  ⟨a,rfl,u,hu,rfl⟩

theorem tile_left (g : G) (C : G ⧸ H) (x : G) (hx : x ∈ tile H Y C) :
    g*x ∈ tile H Y (g • C) := by
  obtain ⟨a,rfl,u,hu,rfl⟩ := hx
  exact ⟨g*a,rfl,u,hu,mul_assoc _ _ _⟩

theorem tile_cover (H : Subgroup G) (hy : Y.Nonempty) (x : G) :
    ∃ C, x ∈ tile H Y C := by
  obtain ⟨u,hu⟩ := hy
  exact ⟨((x*u⁻¹ : G) : G ⧸ H),x*u⁻¹,rfl,u,hu,inv_mul_cancel_right _ _⟩

theorem tile_orbits (ht : ∃ t : Finset G, ∀ y, y ∈ Y ↔ ∃ h ∈ H, ∃ z ∈ t, y = h*z)
    (a : G) (x : G) (hx : x ∈ tile H Y a) : ∃ u ∈ Y, x = a*u := by
  obtain ⟨b,hb,u,hu,rfl⟩ := hx
  obtain ⟨t,ht⟩ := ht
  obtain ⟨h,hh,z,hz,he⟩ := (ht _).mp hu
  have hn : a⁻¹*b ∈ H := QuotientGroup.eq.mp hb.symm
  exact ⟨a⁻¹*b*u,(ht _).mpr ⟨_,H.mul_mem hn hh,z,hz,by simp only [he,mul_assoc]⟩,
    by rw [← mul_assoc,mul_inv_cancel_left]⟩

theorem tile_proj (d : G → G → ℕ) (left : ∀ g x y, d (g*x) (g*y) = d x y)
    (H : Subgroup G) (hy : Y.Nonempty) :
    ∃ p : (G ⧸ H) → G → G, (∀ C x, p C x ∈ tile H Y C) ∧
      (∀ (g : G) C x, p (g • C) (g*x) = g*p C x) ∧
      ∀ C x z, z ∈ tile H Y C → d x (p C x) ≤ d x z := by
  have near (C : G ⧸ H) : ∃ y ∈ tile H Y C, ∀ z ∈ tile H Y C, d 1 y ≤ d 1 z := by
    let T := {n | ∃ y ∈ tile H Y C, d 1 y = n}
    have ht : T.Nonempty := by
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective C
      obtain ⟨u,hu⟩ := hy
      exact ⟨_,a*u,tile_mk a hu,rfl⟩
    obtain ⟨y,hy',he⟩ := Nat.sInf_mem ht
    exact ⟨y,hy',fun z hz => he.le.trans (Nat.sInf_le (s := T) ⟨_,hz,rfl⟩)⟩
  choose q hq hn using near
  refine ⟨fun C x => x*q (x⁻¹ • C),?_,?_,?_⟩
  · intro C x
    simpa only [smul_inv_smul] using tile_left x _ _ (hq (x⁻¹ • C))
  · intro g C x
    simp only [mul_inv_rev,mul_smul,inv_smul_smul,mul_assoc]
  intro C x z hz
  have ht := hn _ _ (tile_left x⁻¹ _ _ hz)
  rw [← left x 1 (q (x⁻¹ • C)),← left x 1 (x⁻¹*z),mul_one,mul_inv_cancel_left] at ht
  exact ht

end

noncomputable section
variable {c : Con Base} {s : Labels} {δ A k : ℕ}
  {H : Subgroup c.Quotient} {Y : Set c.Quotient}

theorem frame_tiles (hf : GDfour c s δ) (hA : 100000000 ≤ A)
    (hk : 100*δ+100 ≤ k/A^2) (h : Frame c s A k H Y) :
    GateFrame (graphDist c s) (tile H Y) δ (k/A^2) k := by
  have hp : 0 < A^2 := by positivity
  have h₁ := Nat.div_mul_le_self k (A^2)
  have ht : 10000*(k/A^2) ≤ k/1000000 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 1000000),mul_comm 10000,mul_assoc]
    exact (Nat.mul_le_mul_left _ (show 10000*1000000 ≤ A^2 by nlinarith)).trans h₁
  have h₂ : 2*k/A^2 ≤ 3*(k/A^2) := by
    have hu := Nat.div_add_mod k (A^2)
    have hv := Nat.mod_lt k hp
    have hx := Nat.div_mul_le_self (2*k) (A^2)
    have hi : 2*k < (2*(k/A^2)+2)*A^2 := by
      rw [add_mul,mul_assoc,Nat.mul_comm (k/A^2)]
      omega
    have hh : 2*k/A^2 < 2*(k/A^2)+2 :=
      lt_of_mul_lt_mul_right (hx.trans_lt hi) (Nat.zero_le _)
    omega
  refine ⟨gd_natFour hf,gd_segments _ _,hk,ht,?_,?_⟩
  · intro C x hx y hy z hz
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective C
    obtain ⟨u,hu,rfl⟩ := tile_orbits h.2.1 a x hx
    obtain ⟨v,hv,rfl⟩ := tile_orbits h.2.1 a y hy
    obtain ⟨w,hw,he⟩ := h.2.2.2.1 u hu v hv (a⁻¹*z) (by
      rw [← gd_left c s a u (a⁻¹*z),← gd_left c s a (a⁻¹*z) v,mul_inv_cancel_left]
      rwa [gd_left c s a u v] at hz)
    rw [← gd_left c s a (a⁻¹*z) w,mul_inv_cancel_left] at he
    exact ⟨a*w,tile_mk a hw,he.trans h₂⟩
  · intro C D hne x hx y hy u hu v hv h₃ h₄
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective C
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective D
    obtain ⟨x,hx',rfl⟩ := tile_orbits h.2.1 a x hx
    obtain ⟨y,hy',rfl⟩ := tile_orbits h.2.1 a y hy
    obtain ⟨u,hu',rfl⟩ := tile_orbits h.2.1 b u hu
    obtain ⟨v,hv',rfl⟩ := tile_orbits h.2.1 b v hv
    have hn : a⁻¹*b ∉ H := fun he => hne (QuotientGroup.eq.mpr he)
    rw [gd_left]
    apply h.2.2.2.2 (a⁻¹*b) hn u hu' v hv' x hx' y hy'
    · rwa [← gd_left c s a x,mul_assoc a⁻¹,mul_inv_cancel_left]
    · rwa [← gd_left c s a y,mul_assoc a⁻¹,mul_inv_cancel_left]

theorem frame_system (hf : GDfour c s δ) (hA : 100000000 ≤ A)
    (hk : 100*δ+100 ≤ k/A^2) (h : Frame c s A k H Y) :
    ∃ P : Walls c.Quotient (c.Quotient ⧸ H),
      P.d = graphDist c s ∧ P.k = k ∧ P.A = A ∧ P.face = tile H Y := by
  have t := frame_tiles hf hA hk h
  obtain ⟨p,hp,he,hn⟩ := tile_proj (graphDist c s) (gd_left c s) H h.1
  have hh := t.tiny
  have ht := Nat.div_le_self k 1000000
  have h₁ : δ ≤ k := by omega
  have h₂ : NatFour (graphDist c s) k :=
    ⟨gd_self _ _,gd_symm _ _,gd_tri _ _,fun x y z w =>
      (hf x y z w).trans (Nat.add_le_add_left h₁ _)⟩
  refine ⟨⟨graphDist c s,k,A,by omega,Nat.mul_le_mul_right k hA,h₂,gd_left c s,
    fun _ _ h => gd_zero h,gd_segments c s,tile H Y,tile_cover H h.1,tile_left,p,hp,he,
    ?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro C x y hy
    exact (t.gate (hp C x) (hn C x) hy).trans (Nat.add_le_add_left (by omega) _)
  · intro C D hd x hx y hy
    exact t.small hd hx hy (hp C x) (hn C x) (hp C y) (hn C y)
  · intro g C hg hne x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective C
    have hu : a⁻¹*(g*a) ∈ H := QuotientGroup.eq.mp hg.symm
    have hv : a⁻¹*(g*a) ≠ 1 := by
      intro he'
      exact hne (by simpa using (mul_right_cancel (show g*a = 1*a by
        rw [one_mul]; exact (inv_mul_eq_one.mp he').symm)))
    have hh := h.2.2.1 _ hu hv (a⁻¹*x)
    rwa [← gd_left c s a (a⁻¹*x),mul_inv_cancel_left,← mul_assoc a (a⁻¹*(g*a)),
      mul_inv_cancel_left,mul_assoc,mul_inv_cancel_left] at hh
  · intro C x hx y hy z hz
    obtain ⟨w,hw,hd⟩ := t.fill C _ hx _ hy z (hz.trans (Nat.le_add_right _ _))
    exact ⟨_,hw,hd.trans (by omega)⟩

end

noncomputable section
variable {c e : Con Base} {s : Labels} {H : Subgroup c.Quotient} {Y : Set c.Quotient}
  {A k L : ℕ} {P : Walls c.Quotient (c.Quotient ⧸ H)}
  {D : c.Quotient → c.Quotient → ℕ}

theorem marked_empty (c : Con Base) : graphDist c ∅ = md c := by
  funext x y
  apply le_antisymm (gd_le_md c _ x y)
  have aux (w : Word) (hw : ∀ a ∈ w, Marked ∅ a) : len c (ev c w) ≤ w.length := by
    induction w with
    | nil => rw [ev_nil,len_one]; omega
    | cons a w ih =>
      have hv : FreeGroup.norm (value a) ≤ 1 := by
        have ha := hw a (by simp)
        simp only [Marked,Finset.notMem_empty,false_or] at ha
        unfold value
        split
        · rcases ha with ha|ha <;> rw [ha,FreeGroup.norm_of]
        · rw [FreeGroup.norm_inv_eq]
          rcases ha with ha|ha <;> rw [ha,FreeGroup.norm_of]
      rw [ev_cons,List.length_cons,add_comm]
      exact (len_mul _ _ _).trans (Nat.add_le_add ((len_mk_le _ _).trans hv)
        (ih fun b hb => hw _ (List.mem_cons_of_mem _ hb)))
  obtain ⟨w,hw,he,hl⟩ := gd_word c ∅ x y
  rw [md,← hl,← he,inv_mul_cancel_left]
  exact aux w hw

theorem marked_transfer (e : Con Base) {d : e.Quotient → e.Quotient → ℕ}
    (hd : NatFour d 82) (hu : ∀ x y, d x y ≤ 2*md e x y)
    (hl : ∀ x y, md e x y ≤ L*d x y) :
    ∃ δ : ℕ, ∀ x y z w, wordDist e x y + wordDist e z w ≤
      max (wordDist e x z + wordDist e y w) (wordDist e x w + wordDist e y z) + δ := by
  have hs := gd_segments e ∅
  have ht := gd_tri e ∅
  have h₀ := gd_self e ∅
  rw [marked_empty] at hs ht h₀
  obtain ⟨δ,hf⟩ := four_transfer (natFour_mul hd L) hs h₀ (md_symm e) ht hl
    (L := L*2) (fun x y => by rw [mul_assoc]; exact Nat.mul_le_mul_left L (hu x y))
  refine ⟨δ,fun x y z w => ?_⟩
  simpa only [md_mk] using hf.four (e.mk' x) (e.mk' y) (e.mk' z) (e.mk' w)

theorem killed_subgroup (P : Walls c.Quotient (c.Quotient ⧸ H)) : H ≤ P.kernelGroup := by
  intro g hg
  apply P.rotation (C := ((1 : c.Quotient) : c.Quotient ⧸ H))
  change ((g*1 : c.Quotient) : c.Quotient ⧸ H) = ((1 : c.Quotient) : c.Quotient ⧸ H)
  apply Eq.symm
  apply QuotientGroup.eq.mpr
  simpa only [inv_one,one_mul,mul_one] using hg

theorem link_length (hF : Frame c s A k H Y)
    (hd : P.d = graphDist c s) (hf : P.face = tile H Y)
    (Q : c.Quotient →* e.Quotient) (hm : ∀ a, Q (c.mk' a) = e.mk' a)
    (hn : ∀ a ∈ P.kernelGroup, Q a = 1) :
    ∃ T, ∀ x y, P.Link x y → md e (Q x) (Q y) ≤ T := by
  obtain ⟨t,ht⟩ := hF.2.1
  obtain ⟨B,hB⟩ := md_le_gd c s
  let R := ∑ v ∈ t, len e (Q v)
  have bound (x : c.Quotient) (hx : x ∈ Y) : len e (Q x) ≤ R := by
    obtain ⟨g,hg,v,hv,rfl⟩ := (ht _).mp hx
    rw [map_mul,hn g (killed_subgroup P hg),one_mul]
    exact Finset.single_le_sum (f := fun v => len e (Q v)) (fun _ _ => Nat.zero_le _) hv
  refine ⟨B*(1000*P.k)+2*R,?_⟩
  intro x y hh
  rcases hh with hh|⟨C,hx,hy⟩
  · rw [hd] at hh
    have hl := (hB x y).trans (Nat.mul_le_mul_left B hh)
    obtain ⟨a,ha,he⟩ := len_rep c (x⁻¹*y)
    rw [md,← map_inv,← map_mul,← ha,hm]
    unfold md at hl
    exact (len_mk_le e a).trans (he.le.trans (hl.trans (Nat.le_add_right _ _)))
  · obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective C
    rw [hf] at hx hy
    obtain ⟨u,hu',rfl⟩ := tile_orbits hF.2.1 a x hx
    obtain ⟨v,hv',rfl⟩ := tile_orbits hF.2.1 a y hy
    rw [map_mul,map_mul,← marked_empty,gd_left,marked_empty,md]
    have h₁ := len_mul e (Q u)⁻¹ (Q v)
    rw [len_inv] at h₁
    have h₂ := bound u hu'
    have h₃ := bound v hv'
    omega

theorem chain_length (h : P.Descent L D)
    (Q : c.Quotient →* e.Quotient) (hn : ∀ a ∈ P.kernelGroup, Q a = 1)
    {T : ℕ} (hb : ∀ x y, P.Link x y → md e (Q x) (Q y) ≤ T) (x y : c.Quotient) :
    md e (Q x) (Q y) ≤ T*D x y := by
  obtain ⟨n,hn',f,h₀,h₁,hs⟩ := h.chain x y
  have ht := gd_tri e ∅
  have hz := gd_self e ∅
  rw [marked_empty] at ht hz
  have aux (i : ℕ) (hi : i ≤ D x y) : md e (Q x) (Q (f i)) ≤ T*i := by
    induction i with
    | zero => rw [h₀,hz,mul_zero]
    | succ i ih =>
      rw [Nat.mul_succ]
      exact (ht _ (Q (f i)) _).trans (Nat.add_le_add (ih (by omega)) (hb _ _ (hs i hi)))
  have hh := aux _ le_rfl
  rwa [h₁,map_mul,hn n hn',one_mul] at hh

end

noncomputable section
variable {c e : Con Base} {s : Labels} {H : Subgroup c.Quotient} {Y : Set c.Quotient}
  {A k L : ℕ} {P : Walls c.Quotient (c.Quotient ⧸ H)}
  {D : c.Quotient → c.Quotient → ℕ}

theorem vanishing (h : P.Descent L D)
    (Q : c.Quotient →* e.Quotient) (hn : ∀ a, Q a = 1 ↔ a ∈ P.kernelGroup)
    (x y : c.Quotient) (he : Q x = Q y) : D x y = 0 := by
  apply h.vanish
  rw [← hn,map_mul,map_inv,he,mul_inv_cancel]

theorem marked_upper (h : P.Descent L D) (hd : P.d = graphDist c s)
    (Q : c.Quotient →* e.Quotient) (hm : ∀ a, Q (c.mk' a) = e.mk' a)
    (hn : ∀ a, Q a = 1 ↔ a ∈ P.kernelGroup) (x y : c.Quotient) :
    D x y ≤ 2*md e (Q x) (Q y) := by
  by_cases he : Q x = Q y
  · rw [vanishing h Q hn x y he]; omega
  have hpos : 0 < md e (Q x) (Q y) := by
    rw [← marked_empty]
    exact Nat.pos_of_ne_zero fun hz => he (gd_zero hz)
  obtain ⟨a,ha,hl⟩ := len_rep e ((Q x)⁻¹*Q y)
  have hz := vanishing h Q hn (x*c.mk' a) y (by rw [map_mul,hm,ha,mul_inv_cancel_left])
  have hu := h.upper x (x*c.mk' a)
  rw [hd,show graphDist c s x (x*c.mk' a) = graphDist c s 1 (c.mk' a) by rw [← gd_left c s x 1,mul_one]] at hu
  have hv := gd_le_md c s 1 (c.mk' a)
  rw [md,inv_one,one_mul] at hv
  have hb := hv.trans ((len_mk_le c a).trans hl.le)
  have hh := h.four.tri x (x*c.mk' a) y
  rw [hz,add_zero] at hh
  have hk := P.pos
  have hw : 0 < 1000*P.k := by omega
  apply Nat.le_of_mul_le_mul_left _ hw
  have ht := Nat.mul_le_mul_left (1000*P.k) hh
  have h₁ := Nat.le_mul_of_pos_left (md e (Q x) (Q y)) hw
  have h₂ := Nat.le_mul_of_pos_right (1000*P.k) hpos
  change graphDist c s 1 (c.mk' a) ≤ md e (Q x) (Q y) at hb
  rw [mul_left_comm (1000*P.k) 2]
  omega

theorem quotient_four (hF : Frame c s A k H Y)
    (hd : P.d = graphDist c s) (hf : P.face = tile H Y) (h : P.Descent L D)
    (Q : c.Quotient →* e.Quotient) (hm : ∀ a, Q (c.mk' a) = e.mk' a)
    (hn : ∀ a, Q a = 1 ↔ a ∈ P.kernelGroup) :
    ∃ δ : ℕ, ∀ x y z w, wordDist e x y + wordDist e z w ≤
      max (wordDist e x z + wordDist e y w) (wordDist e x w + wordDist e y z) + δ := by
  have hq : Function.Surjective Q := by
    intro x
    obtain ⟨a,rfl⟩ := e.mk'_surjective x
    exact ⟨_,hm a⟩
  choose f h₁ using hq
  let d := fun x y => D (f x) (f y)
  have h₂ : NatFour d 82 := ⟨fun x => h.four.self _,fun x y => h.four.symm _ _,
    fun x y z => h.four.tri _ _ _,fun x y z w => h.four.four _ _ _ _⟩
  have hk : ∀ a ∈ P.kernelGroup, Q a = 1 := fun a => (hn a).mpr
  obtain ⟨T,hT⟩ := link_length hF hd hf Q hm hk
  refine marked_transfer e h₂ (L := T) ?_ ?_
  · intro x y
    simpa only [h₁] using marked_upper h hd Q hm hn (f x) (f y)
  · intro x y
    simpa only [h₁] using chain_length h Q hk hT (f x) (f y)

theorem separated_links (hd : P.d = graphDist c s) (hf : P.face = tile H Y) (hk : P.k = k)
    (h : P.Descent L D) (hF : Frame c s A k H Y) {a b : c.Quotient}
    (ho : Oscillation c s Y k a b) : SparseControl (graphDist c s) D (1000*k) L a b := by
  intro x y hxy
  obtain ⟨f,h₀,h₁,hs⟩ := h.shortChain x y (by rwa [hd,hk])
  let d := graphDist c s
  have step (u v : c.Quotient) (he : P.Link u v) :
      d a v + d b u ≤ d a u + d b v + 4000*k := by
    rcases he with he|⟨C,hu,hv⟩
    · rw [hd,hk] at he
      have ht := gd_tri c s a u v
      have hr := gd_tri c s b v u
      rw [gd_symm c s v u] at hr
      unfold d
      omega
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective C
    rw [hf] at hu hv
    obtain ⟨u,hu',rfl⟩ := tile_orbits hF.2.1 g u hu
    obtain ⟨v,hv',rfl⟩ := tile_orbits hF.2.1 g v hv
    exact (ho g v hv' u hu').trans (Nat.add_le_add_left (by omega) _)
  have aux (i : ℕ) (hi : i ≤ D x y) :
      d a (f i) + d b x ≤ d a x + d b (f i) + 4*(1000*k*i) := by
    induction i with
    | zero => rw [h₀]; omega
    | succ i ih =>
      have ht := step _ _ (hs i hi)
      have hh := ih (by omega)
      rw [Nat.mul_succ]
      omega
  have hh := aux _ le_rfl
  rwa [h₁] at hh

end

noncomputable section
variable {c : Con Base} {s : Labels} {H : Subgroup c.Quotient} {Y : Set c.Quotient}
  {A k L : ℕ} {P : Walls c.Quotient (c.Quotient ⧸ H)}
  {D : c.Quotient → c.Quotient → ℕ}

theorem killed_quotient (P : Walls c.Quotient (c.Quotient ⧸ H)) :
    ∃ (e : Con Base) (Q : c.Quotient →* e.Quotient), c ≤ e ∧
      (∀ a, Q (c.mk' a) = e.mk' a) ∧ ∀ a, Q a = 1 ↔ a ∈ P.kernelGroup := by
  let _ := P.normal
  let f := QuotientGroup.mk' P.kernelGroup
  let e := Con.ker (f.comp c.mk')
  have he (a b : Base) : e a b ↔ f (c.mk' a) = f (c.mk' b) := Iff.rfl
  have hl : c ≤ e := by
    intro a b h
    exact (he a b).mpr (congrArg f (c.eq.mpr h))
  have hm : c ≤ Con.ker e.mk' := fun _ _ h => Con.ker_apply.mpr (e.eq.mpr (hl h))
  let Q := c.lift e.mk' hm
  have hq (a : Base) : Q (c.mk' a) = e.mk' a := rfl
  refine ⟨e,Q,hl,hq,?_⟩
  intro a
  obtain ⟨z,rfl⟩ := c.mk'_surjective a
  have hrel : (e.mk' z = e.mk' 1) ↔ e z 1 := e.eq
  rw [hq,← map_one e.mk',hrel,he,map_one,map_one]
  exact QuotientGroup.eq_one_iff _

theorem finish_stage (hF : Frame c s A k H Y) (hd : P.d = graphDist c s)
    (hf : P.face = tile H Y) (hr : P.RootFree) (h : P.Descent L D)
    (hc : ∃ a b : Base, ¬ c (a*b) (b*a) ∧
      P.d (c.mk' (a*b)) (c.mk' (b*a)) ≤ 1000*P.k*L) :
    ∃ e : Con Base, c ≤ e ∧ Stage e ∅ ∧ Kills c e H ∧
      ∀ x y : Base, e x y → D (c.mk' x) (c.mk' y) = 0 := by
  obtain ⟨e,Q,hl,hm,hn⟩ := killed_quotient P
  have hv (x y : Base) (hxy : e x y) : D (c.mk' x) (c.mk' y) = 0 :=
    vanishing h Q hn _ _ (by rw [hm,hm]; exact e.eq.mpr hxy)
  refine ⟨e,hl,⟨?_,?_,quotient_four hF hd hf h Q hm hn,by simp⟩,?_,hv⟩
  · obtain ⟨a,b,hne,hb⟩ := hc
    exact ⟨a,b,fun he => hne (c.eq.mp (h.localEq _ _ hb (hv _ _ he)))⟩
  · intro x n hpos he
    have hg : c.mk' x ^ n ∈ P.kernelGroup := by
      rw [← hn,← map_pow,hm,← map_one e.mk']
      exact e.eq.mpr he
    apply e.eq.mp
    change e.mk' x = e.mk' 1
    rw [map_one,← hm,hn]
    exact hr _ n hpos hg
  · intro x hx
    apply e.eq.mp
    change e.mk' x = e.mk' 1
    rw [map_one,← hm,hn]
    exact killed_subgroup P hx

theorem coneFrom (h : Intrinsic) : ConeClaim := by
  refine ⟨82,?_⟩
  intro L hL
  let A := 100000000*(L+1)
  have hA : 100000000 ≤ A := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨A,1000,hA,le_rfl,?_⟩
  intro c s hp
  obtain ⟨δ,hδ⟩ := gd_hyperbolic hp s
  obtain ⟨a,b,hab⟩ := hp.1
  let t := graphDist c s (c.mk' (a*b)) (c.mk' (b*a))
  refine ⟨(100*δ+100)*A^2 + t,?_⟩
  intro k hk H Y hF
  have hk' : 100*δ+100 ≤ k/A^2 :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < A^2)).mpr (by omega)
  obtain ⟨P,hd,hkP,hAP,hf⟩ := frame_system hδ hA hk' hF
  obtain ⟨hr,D,he⟩ := h P (stage_torsion hp) L hAP.ge
  have ht : P.d (c.mk' (a*b)) (c.mk' (b*a)) ≤ 1000*P.k*L := by
    rw [hd,hkP]
    change t ≤ _
    exact le_trans (by omega : t ≤ 1000*k) (Nat.le_mul_of_pos_right _ hL)
  obtain ⟨e,hl,hs,hkill,hv⟩ := finish_stage hF hd hf hr he ⟨a,b,hab,ht⟩
  refine ⟨e,D,hl,hs,hkill,he.four,?_,hv,?_,fun _ _ ho => separated_links hd hf hkP he hF ho⟩
  · simpa only [hd,hkP] using he.upper
  · simpa only [hd,hkP] using he.localEq

end

theorem coneQuotient : ConeClaim := coneFrom elementary

theorem metricFilling : FillingClaim := fillingFrom coneQuotient

theorem labelledGraphs : RandomClaim := labelledFrom build_diagram

theorem with_barrier {c e : Con Base} {p : Finset Requests} {R : Finset c.Quotient}
    {ε : ℝ} {a : Requests} {B : Finset Word} (ha : a ∈ p)
    (hsize : a.2.card = sizeAt a.1)
    (hB : mass a.1 B + ε < 1) (hε : 0 < ε)
    (hc : Tracks c (Good a.2 B))
    (he : Tracks e (fun w => Good a.2 B w ∧ Avoids c R w))
    (hR : SmallLoss c p R ε) : Protected e a.1 a.2 := by
  classical
  let X := {v : Word | Good a.2 B v ∧ ev c v ∈ R}
  have hfin : X.Finite := by
    refine Set.Finite.of_finite_image (f := ev c) ?_ ?_
    · exact R.finite_toSet.subset (by rintro _ ⟨v,hv,rfl⟩; exact hv.2)
    · intro u hu v hv huv
      exact hc.1 hu.1 hv.1 huv
  let U := hfin.toFinset
  have hU (v : Word) : v ∈ U ↔ Good a.2 B v ∧ ev c v ∈ R := hfin.mem_toFinset
  have hcard : U.card ≤ R.card := by
    refine Finset.card_le_card_of_injOn (ev c) ?_ ?_
    · exact fun v hv => ((hU v).mp hv).2
    · exact fun u hu v hv huv => hc.1 ((hU u).mp hu).1 ((hU v).mp hv).1 huv
  have hsum : mass a.1 U ≤ ε := by
    by_cases hh : U.Nonempty
    · have hr : (0:ℝ) < R.card := by exact_mod_cast hh.card_pos.trans_le hcard
      apply le_of_mul_le_mul_left _ hr
      unfold mass
      rw [Finset.mul_sum]
      have ht : (U.card : ℝ) ≤ R.card := by exact_mod_cast hcard
      calc
        _ ≤ ∑ _v ∈ U, ε := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hg,hm⟩ := (hU v).mp hv
          exact hR a ha v hg.1 hm
        _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul]; gcongr
    · have hem : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
      simpa [mass,hem] using hε.le
  have hbound : mass a.1 (B ∪ U) < 1 := by
    have hh : mass a.1 (B ∪ U) ≤ mass a.1 B + mass a.1 U := by
      unfold mass
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => charge_nn _ _)
    linarith
  have hon (w : Word) (hw : Good a.2 (B ∪ U) w) : Good a.2 B w ∧ Avoids c R w := by
    have hbase : Good a.2 B w :=
      ⟨hw.1,hw.2.1,fun v hv => hw.2.2 v (Finset.mem_union.mpr (.inl hv))⟩
    refine ⟨hbase, ?_⟩
    intro v hv hm
    exact hw.2.2 v (Finset.mem_union.mpr (.inr ((hU v).mpr ⟨good_chunk hbase hv,hm⟩))) hv
  have single (x : Base) (hx : x ∈ a.2) : Good a.2 (B ∪ U) [(x,true)] := by
    refine ⟨by simp [hx], FreeGroup.IsReduced.singleton, ?_⟩
    intro v hv hsub
    have hl := Finset.single_le_sum (f := charge a.1) (fun w _ => charge_nn a.1 w) hv
    have h2 : (2:ℝ) ≤ width a.1 := by exact_mod_cast width_ge a.1
    have hpos : (0:ℝ) < width a.1 := by linarith
    have hlt := hl.trans_lt hbound
    rcases (List.infix_singleton_iff _ _).mp hsub with rfl|rfl
    · simp [charge] at hlt
      exact (width_ge a.1).not_gt (by rw [hlt]; decide)
    · simp [charge, hpos.ne'] at hlt
  obtain ⟨k,hk⟩ := he.2
  refine ⟨hsize,?_,B ∪ U,hbound,?_,k,fun w hw => hk w (hon w hw)⟩
  · intro x hx y hy hxy
    have hh := he.1 (hon _ (single x hx)) (hon _ (single y hy))
      (by simpa only [readLetters,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        if_true,mul_one] using hxy)
    exact congrArg Prod.fst (List.cons.inj hh).1
  · intro u hu v hv huv
    exact he.1 (hon u hu) (hon v hv) huv

theorem graphicalFrom (hM : FillingClaim) (hG : RandomClaim) :
    ∀ D : ℕ, ∃ M : ℕ, ∀ (s : Labels), M ≤ s.card →
      ∀ (c : Con Base) (p : Finset Requests), Stage c p → Separate c s → Thin c s →
        ∃ e : Con Base, c ≤ e ∧ Stage e p ∧ Pattern e s D := by
  classical
  obtain ⟨A,hA,hm⟩ := hM
  intro D
  obtain ⟨M,hg⟩ := hG A hA D
  refine ⟨M, ?_⟩
  intro s hs c p hp hsep hthin
  have prior (a : Requests) (ha : a ∈ p) : ∃ B : Finset Word,
      mass a.1 B < 1 ∧ Tracks c (Good a.2 B) := (hp.2.2.2 a ha).2.2
  choose! B hb ht using prior
  have slack : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ p, mass a.1 (B a) + ε < 1 := by
    by_cases hn : p.Nonempty
    · obtain ⟨b,hb',hmax⟩ := p.exists_max_image (fun a => mass a.1 (B a)) hn
      refine ⟨(1 - mass b.1 (B b)) / 2, by linarith [hb b hb'], ?_⟩
      intro a ha
      have ha' : mass a.1 (B a) ≤ mass b.1 (B b) := hmax a ha
      linarith [hb b hb']
    · exact ⟨1,one_pos,fun a ha => (hn ⟨a,ha⟩).elim⟩
  obtain ⟨ε,hε,hb'⟩ := slack
  obtain ⟨K,hK⟩ := hm c s p B hp ht
  obtain ⟨k,hk,H,Y,R,hf,hbarr,hl,hpat⟩ := hg s hs c p hp hsep hthin K ε hε
  obtain ⟨e,hle,he,hkill,ht'⟩ := hK k hk H Y R hf hbarr
  refine ⟨e,hle,⟨he.1,he.2.1,he.2.2.1,?_⟩,hpat e hle hkill⟩
  intro a ha
  exact with_barrier ha (hp.2.2.2 a ha).1 (hb' a ha) hε (ht a ha) (ht' a ha) hl

theorem graphical :
    ∀ D : ℕ, ∃ M : ℕ, ∀ (s : Labels), M ≤ s.card →
      ∀ (c : Con Base) (p : Finset Requests), Stage c p → Separate c s → Thin c s →
        ∃ e : Con Base, c ≤ e ∧ Stage e p ∧ Pattern e s D :=
  graphicalFrom metricFilling labelledGraphs

theorem force :
    ∀ D : ℕ, ∃ M : ℕ, ∀ (s : Labels), M ≤ s.card →
      ∀ (c : Con Base) (p : Finset Requests), Stage c p →
        ∃ e : Con Base, c ≤ e ∧ Stage e p ∧ (Separate e s → ¬ Fits e s D) := by
  intro D
  obtain ⟨M,hM⟩ := graphical D
  refine ⟨max M ((4*D)^2), ?_⟩
  intro s hs c p h
  by_cases hsep : Separate c s
  · by_cases hf : Fits c s D
    · obtain ⟨e,he,hs',hg⟩ := hM s ((le_max_left _ _).trans hs) c p h hsep
        (thin_of_fits hf ((le_max_right _ _).trans hs))
      exact ⟨e,he,hs',fun _ => pattern_obstructs hg⟩
    · exact ⟨c,le_rfl,h,fun _ => hf⟩
  · exact ⟨c,le_rfl,h,fun h' => (hsep h').elim⟩

open Filter Topology

theorem limitFits (c : ℕ → Con Base) (hc : Monotone c) (e : Con Base)
    (he : ∀ x y, e x y ↔ ∃ j, c j x y) (s : Labels) (D : ℕ)
    (h : ∃ k, ∀ j ≥ k, Fits (c j) s D) : Fits e s D := by
  obtain ⟨k, hk⟩ := h
  have hn : ∀ n : ℕ, Fits (c (k+n)) s D := fun n => hk _ (by omega)
  unfold Fits at hn
  choose r hr using hn
  obtain ⟨v, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq r
  have hv' (x a : Base) : ∀ᶠ n in atTop, r (φ n) x a = v x a := by
    have hh := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hv x) a
    rw [nhds_discrete, tendsto_pure] at hh
    exact hh
  refine ⟨v, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨j,hj⟩ := (he _ _).mp hxy
    funext a
    obtain ⟨n,⟨hx,hy⟩,hn⟩ :=
      (((hv' x a).and (hv' y a)).and (eventually_ge_atTop j)).exists
    have hm : n ≤ φ n := hφ.id_le n
    have heq := (hr (φ n)).1 x y (hc (show j ≤ k + φ n by omega) hj)
    rw [← hx, ← hy, heq]
  · intro x
    have ht : ∀ᶠ n in atTop, ∀ a ∈ s,
        r (φ n) x a = v x a ∧ r (φ n) (x * a⁻¹) a = v (x * a⁻¹) a :=
      (eventually_all_finset s).mpr fun a _ => (hv' x a).and (hv' (x * a⁻¹) a)
    obtain ⟨n,hn⟩ := ht.exists
    have h₁ : (s.filter fun a => v x a = true) =
        (s.filter fun a => r (φ n) x a = true) :=
      Finset.filter_congr fun a ha => by rw [(hn a ha).1]
    have h₂ : (s.filter fun a => v (x * a⁻¹) a = false) =
        (s.filter fun a => r (φ n) (x * a⁻¹) a = false) :=
      Finset.filter_congr fun a ha => by rw [(hn a ha).2]
    rw [h₁, h₂]
    exact (hr (φ n)).2 x

def unionCon (c : ℕ → Con Base) (h : Monotone c) : Con Base where
  r x y := ∃ n, c n x y
  iseqv := by
    refine ⟨fun x => ⟨0, (c 0).refl x⟩, ?_, ?_⟩
    · rintro x y ⟨i, hi⟩
      exact ⟨i, (c i).symm hi⟩
    · rintro x y z ⟨i, hi⟩ ⟨j, hj⟩
      exact ⟨max i j, (c _).trans (h (le_max_left i j) hi) (h (le_max_right i j) hj)⟩
  mul' := by
    rintro w x y z ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, (c _).mul (h (le_max_left i j) hi) (h (le_max_right i j) hj)⟩

theorem sep_of_le {c e : Con Base} {s : Labels} (h : c ≤ e) (hs : Separate e s) :
    Separate c s := by
  intro a ha b hb hab
  exact hs ha hb ((e.eq).mpr (h ((c.eq).mp hab)))

theorem fits_of_le {c e : Con Base} {s : Labels} {D : ℕ} (h : c ≤ e)
    (hf : Fits e s D) : Fits c s D := by
  obtain ⟨r, hr, hl⟩ := hf
  exact ⟨r, fun x y hxy => hr x y (h hxy), hl⟩

abbrev State := {z : Con Base × Finset Requests // Stage z.1 z.2 ∧ (z.1 = ⊥ ∨ z.2.Nonempty)}

theorem diagonal : ∃ c : Con Base, Supply c ∧ Scarce c := by
  classical
  choose M hM using force
  obtain ⟨q,hq⟩ := exists_surjective_nat Requests
  have step : ∀ (i : ℕ) (u : State), ∃ v : State,
      u.val.1 ≤ v.val.1 ∧ u.val.2 ⊆ v.val.2 ∧
      (∃ s, (i,s) ∈ v.val.2) ∧
      (M (q i).1 ≤ (q i).2.card → Separate v.val.1 (q i).2 →
        ¬ Fits v.val.1 (q i).2 (q i).1) := by
    intro i u
    obtain ⟨s, hs⟩ := introduce u.property.1 u.property.2 i
    by_cases hh : M (q i).1 ≤ (q i).2.card
    · obtain ⟨e,hle,he,hf⟩ := hM _ _ hh _ _ hs
      exact ⟨⟨(e,insert (i,s) u.val.2), he, Or.inr ⟨_, Finset.mem_insert_self _ _⟩⟩, hle, Finset.subset_insert _ _,
        ⟨s, Finset.mem_insert_self _ _⟩, fun _ => hf⟩
    · exact ⟨⟨(u.val.1, insert (i,s) u.val.2), hs, Or.inr ⟨_, Finset.mem_insert_self _ _⟩⟩, le_rfl, Finset.subset_insert _ _,
        ⟨s, Finset.mem_insert_self _ _⟩, fun h => (hh h).elim⟩
  choose advance hn using step
  let z : ℕ → State := Nat.rec (motive := fun _ => State) ⟨(⊥, ∅), initial, Or.inl rfl⟩ advance
  let c (i : ℕ) := (z i).val.1
  let p (i : ℕ) := (z i).val.2
  have hc : Monotone c := monotone_nat_of_le_succ fun i => (hn i (z i)).1
  have hp : Monotone p := monotone_nat_of_le_succ fun i => (hn i (z i)).2.1
  let e := unionCon c hc
  have hem (j : ℕ) : c j ≤ e := fun _ _ h => ⟨j,h⟩
  refine ⟨e, ?_, ?_⟩
  · intro i
    obtain ⟨s,hs⟩ := (hn i (z i)).2.2.1
    have pr (j : ℕ) (hj : i+1 ≤ j) : Protected (c j) i s :=
      (z j).property.1.2.2.2 (i,s) (hp hj (show (i,s) ∈ p (i+1) from hs))
    refine ⟨s, (pr _ le_rfl).1, ?_, limitFits c hc e (fun _ _ => Iff.rfl) s _
      ⟨i+1, fun j hj => protectedFits (pr j hj)⟩⟩
    intro x hx y hy hxy
    obtain ⟨j,hj⟩ := (show ∃ j, c j x y from (e.eq).mp hxy)
    have hs' := (pr (max (i+1) j) (le_max_left _ _)).2.1
    exact hs' hx hy ((c _).eq.mpr (hc (le_max_right _ _) hj))
  · intro D
    refine ⟨M D, ?_⟩
    intro s hcard hsep hfit
    obtain ⟨i, hi⟩ := hq (D,s)
    have hf : M (q i).1 ≤ (q i).2.card → Separate (c (i+1)) (q i).2 →
        ¬ Fits (c (i+1)) (q i).2 (q i).1 := (hn i (z i)).2.2.2
    rw [hi] at hf
    exact hf hcard (sep_of_le (hem (i+1)) hsep) (fits_of_le (hem (i+1)) hfit)

theorem countLoad {G : Type} (f : G → ENNReal) (t : Labels) (g : Base → G)
    (hg : Set.InjOn g t) (h : ∀ a ∈ t, 1 ≤ f (g a) + f (g a))
    (C : ENNReal) (hc : (∑' x, f x) ≤ C) (D : ℕ) (hd : C+C < D) : t.card ≤ D := by
  classical
  have hl : ∑ a ∈ t, f (g a) ≤ C := by
    rw [← Finset.sum_image hg]
    exact (ENNReal.sum_le_tsum _).trans hc
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib] at hh
  have hle : (t.card : ENNReal) ≤ D := by
    simpa using (hh.trans (add_le_add hl hl)).trans hd.le
  exact_mod_cast hle

theorem finiteTest (c : Con Base) (S : Set c.Quotient)
    (h : t1Norm c.Quotient (S.indicator (fun _ => (1 : ℂ))) < ⊤) :
    ∃ D, ∀ s : Labels, Separate c s → (∀ a ∈ s, c.mk' a ∈ S) → Fits c s D := by
  classical
  unfold t1Norm at h
  obtain ⟨C, ⟨u,v,hval,hc⟩, ht⟩ := sInf_lt_iff.mp h
  obtain ⟨D, hd⟩ := ENNReal.exists_nat_gt (ENNReal.add_lt_top.mpr ⟨ht,ht⟩).ne
  let U (x y : c.Quotient) : ENNReal := ‖u x y‖₊
  let V (x y : c.Quotient) : ENNReal := ‖v x y‖₊
  have hsum (x a : c.Quotient) (ha : a ∈ S) :
      1 ≤ U x (x*a) + V x (x*a) := by
    have heq := hval x (x*a)
    rw [inv_mul_cancel_left, Set.indicator_of_mem ha] at heq
    have hh := nnnorm_add_le (u x (x*a)) (v x (x*a))
    rw [← heq, nnnorm_one] at hh
    exact ENNReal.coe_le_coe.mpr hh
  let r (x a : Base) := decide (V (c.mk' x) (c.mk' x * c.mk' a) ≤
      U (c.mk' x) (c.mk' x * c.mk' a))
  refine ⟨D, ?_⟩
  intro s hs hmem
  refine ⟨r, ?_, ?_⟩
  · intro x y hxy
    have he : c.mk' x = c.mk' y := c.eq.mpr hxy
    simp only [r,he]
  intro x
  constructor
  · refine countLoad (U (c.mk' x)) _ (fun a => c.mk' x * c.mk' a) ?_ ?_ C ?_ D hd
    · intro a ha b hb hab
      exact hs (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 (mul_left_cancel hab)
    · intro a ha
      obtain ⟨ha,hr⟩ := Finset.mem_filter.mp ha
      simp only [r, decide_eq_true_eq] at hr
      exact (hsum _ _ (hmem a ha)).trans (add_le_add le_rfl hr)
    · rw [hc]
      exact (le_iSup (fun y => ∑' t, U y t) (c.mk' x)).trans le_self_add
  · refine countLoad (fun y => V y (c.mk' x)) _ (fun a => c.mk' x * (c.mk' a)⁻¹)
      ?_ ?_ C ?_ D hd
    · intro a ha b hb hab
      exact hs (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
        (inv_injective (mul_left_cancel hab))
    · intro a ha
      obtain ⟨ha,hr⟩ := Finset.mem_filter.mp ha
      simp only [r, map_mul, map_inv, inv_mul_cancel_right, decide_eq_false_iff_not, not_le] at hr
      have hh := hsum (c.mk' x * (c.mk' a)⁻¹) _ (hmem a ha)
      rw [inv_mul_cancel_right] at hh
      exact hh.trans (add_le_add hr.le le_rfl)
    · rw [hc]
      exact (le_iSup (fun t => ∑' y, V y t) (c.mk' x)).trans le_add_self

theorem noIndicator {c : Con Base} (h : Scarce c) :
    ¬ ∃ S : Set c.Quotient, S.Infinite ∧
      t1Norm c.Quotient (S.indicator (fun _ => (1 : ℂ))) < ⊤ := by
  classical
  rintro ⟨S,hS,ht⟩
  obtain ⟨D,hD⟩ := finiteTest c S ht
  obtain ⟨M,hM⟩ := h D
  obtain ⟨t,htS,htc⟩ := hS.exists_subset_card_eq M
  let f := Function.surjInv c.mk'_surjective
  have hf : Function.RightInverse f c.mk' := Function.rightInverse_surjInv _
  have hs : Separate c (t.image f) := by
    intro a ha b hb heq
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    rw [hf x, hf y] at heq
    rw [heq]
  refine hM (t.image f) (by rw [Finset.card_image_of_injective t hf.injective, htc]) hs
    (hD _ hs ?_)
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  rw [hf x]
  exact htS hx

noncomputable def wt (i : ℕ) := ENNReal.ofReal ((1/8 : ℝ) ^ i)

theorem sparseSum {G : Type} (t : Finset G) (w : ENNReal) (f : G → ENNReal)
    (bound : ∀ x, f x ≤ w) (supp : ∀ x, f x ≠ 0 → x ∈ t)
    (D : ℕ) (hD : t.card ≤ D) : ∑' x, f x ≤ D * w := by
  rw [tsum_eq_sum (s := t) (fun x hx => by by_contra h; exact hx (supp x h))]
  calc
    _ ≤ ∑ _x ∈ t, w := Finset.sum_le_sum fun x _ => bound x
    _ = (t.card : ENNReal) * w := by simp [nsmul_eq_mul]
    _ ≤ _ := by gcongr

theorem oneSlice (c : Con Base) (s : Labels) (D : ℕ) (hs : Separate c s)
    (hf : Fits c s D) (w : ENNReal) :
    ∃ (t : Finset c.Quotient) (f : c.Quotient → ENNReal)
        (u v : c.Quotient → c.Quotient → ENNReal),
      t.card = s.card ∧ (∀ x ∈ t, f x = w) ∧
      (∀ x y, f (x⁻¹*y) = u x y + v x y) ∧
      (∀ x, ∑' y, u x y ≤ D * w) ∧ (∀ y, ∑' x, v x y ≤ D * w) := by
  classical
  obtain ⟨r,hr,hl⟩ := hf
  let l := Function.surjInv c.mk'_surjective
  have hL (x) : c.mk' (l x) = x := Function.rightInverse_surjInv _ x
  let t := s.image c.mk'
  let p (x y : c.Quotient) := ∃ a ∈ s, c.mk' a = x⁻¹*y ∧ r (l x) a = true
  let f (x : c.Quotient) := if x ∈ t then w else 0
  let u (x y : c.Quotient) := if p x y then f (x⁻¹*y) else 0
  let v (x y : c.Quotient) := if p x y then 0 else f (x⁻¹*y)
  have hb (x) : f x ≤ w := by unfold f; split <;> simp
  refine ⟨t,f,u,v, Finset.card_image_of_injOn hs, fun x hx => if_pos hx, ?_, ?_, ?_⟩
  · intro x y
    by_cases hp : p x y <;> simp [u,v,hp]
  · intro x
    let T := s.filter fun a => r (l x) a = true
    refine sparseSum (T.image fun a => x * c.mk' a) _ _ ?_ ?_ D
      (Finset.card_image_le.trans (hl (l x)).1)
    · intro y
      unfold u
      split
      · exact hb _
      · exact zero_le
    · intro y hy
      by_cases hp : p x y
      · obtain ⟨a,ha,he,ht⟩ := hp
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,ht⟩,
          eq_inv_mul_iff_mul_eq.mp he⟩
      · exact (hy (if_neg hp)).elim
  · intro y
    let T := s.filter fun a => r (l y * a⁻¹) a = false
    refine sparseSum (T.image fun a => y * (c.mk' a)⁻¹) _ _ ?_ ?_ D
      (Finset.card_image_le.trans (hl (l y)).2)
    · intro x
      unfold v
      split
      · exact zero_le
      · exact hb _
    · intro x hx
      have hp : ¬ p x y := fun h => hx (if_pos h)
      have ht : x⁻¹*y ∈ t := by
        by_contra hh
        exact hx (by simp only [v, if_neg hp, f, if_neg hh])
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp ht
      have he' : y * (c.mk' a)⁻¹ = x :=
        mul_inv_eq_iff_eq_mul.mpr (eq_inv_mul_iff_mul_eq.mp he).symm
      have hxy : c (l y * a⁻¹) (l x) := by
        apply c.eq.mp
        change c.mk' (l y * a⁻¹) = c.mk' (l x)
        rw [map_mul, map_inv, hL, hL, he']
      refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,he'⟩
      rw [hr _ _ hxy]
      cases h : r (l x) a
      · rfl
      · exact (hp ⟨a,ha,he,h⟩).elim

theorem loadFinite : (∑' i, ((width i + 2 : ℕ) : ENNReal) * wt i) < ⊤ := by
  let f (i : ℕ) := ((width i : ℝ) + 2) * (1/8 : ℝ)^i
  have hs : Summable f := by
    have hg := (summable_geometric_of_lt_one (r := (1/8 : ℝ)) (by norm_num)
      (by norm_num)).mul_left 2
    refine (Summable.add (summable_geometric_two.mul_left 16) hg).congr ?_
    intro i
    dsimp [f,width]
    push_cast
    rw [pow_add, pow_mul, add_mul, mul_right_comm, ← mul_pow]
    ring
  have he (i : ℕ) : ((width i + 2 : ℕ) : ENNReal) * wt i = ENNReal.ofReal (f i) := by
    unfold f wt
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by unfold f; positivity) hs]
  exact ENNReal.ofReal_lt_top

theorem weightGrowth (i : ℕ) :
    (sizeAt i : ENNReal) * (wt i)^2 = ENNReal.ofReal (32768 * (4 : ℝ)^i) := by
  unfold wt
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold sizeAt
  push_cast
  rw [pow_add, pow_mul, ← pow_mul (1 / 8 : ℝ), Nat.mul_comm i 2, pow_mul (1 / 8 : ℝ),
    mul_right_comm, ← mul_pow]
  ring

noncomputable def asC (a : ENNReal) : ℂ := a.toReal

theorem norm_asC {a : ENNReal} (ha : a ≠ ⊤) : (‖asC a‖₊ : ENNReal) = a := by
  change ‖(a.toReal : ℂ)‖ₑ = a
  rw [← ofReal_norm, Complex.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha]

theorem series {c : Con Base} (h : Supply c) :
    ∃ f : c.Quotient → ℂ, t1Norm c.Quotient f < ⊤ ∧
      ∑' g, (‖f g‖₊ : ENNReal) ^ 2 = ⊤ := by
  classical
  choose s hs using h
  choose t f u v ht using fun i =>
    oneSlice c (s i) _ (hs i).2.1 (hs i).2.2 (wt i)
  let F (x : c.Quotient) := ∑' i, f i x
  let U (x y : c.Quotient) := ∑' i, u i x y
  let V (x y : c.Quotient) := ∑' i, v i x y
  let C := ∑' i, ((width i + 2 : ℕ) : ENNReal) * wt i
  have hC : C < ⊤ := loadFinite
  have hU (x) : ∑' y, U x y ≤ C := by
    unfold U
    rw [ENNReal.tsum_comm]
    exact ENNReal.tsum_le_tsum fun i => (ht i).2.2.2.1 x
  have hV (y) : ∑' x, V x y ≤ C := by
    unfold V
    rw [ENNReal.tsum_comm]
    exact ENNReal.tsum_le_tsum fun i => (ht i).2.2.2.2 y
  have hu (x y) : U x y ≠ ⊤ :=
    ((ENNReal.le_tsum y).trans_lt ((hU x).trans_lt hC)).ne
  have hv (x y) : V x y ≠ ⊤ :=
    ((ENNReal.le_tsum x).trans_lt ((hV y).trans_lt hC)).ne
  have he (x y) : F (x⁻¹*y) = U x y + V x y := by
    unfold F U V
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun i => (ht i).2.2.1 x y
  have hf (x) : F x ≠ ⊤ := by
    have hx := he 1 x
    rw [inv_one, one_mul] at hx
    rw [hx]
    exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (hu _ _),
      lt_top_iff_ne_top.mpr (hv _ _)⟩).ne
  refine ⟨fun x => asC (F x), ?_, ?_⟩
  · unfold t1Norm
    apply sInf_lt_iff.mpr
    refine ⟨_, ⟨fun x y => asC (U x y), fun x y => asC (V x y), ?_, rfl⟩, ?_⟩
    · intro x y
      change asC (F (x⁻¹ * y)) = asC (U x y) + asC (V x y)
      rw [he]
      unfold asC
      rw [ENNReal.toReal_add (hu _ _) (hv _ _), Complex.ofReal_add]
    · simp_rw [fun x y => norm_asC (hu x y), fun x y => norm_asC (hv x y)]
      exact ENNReal.add_lt_top.mpr ⟨(iSup_le hU).trans_lt hC, (iSup_le hV).trans_lt hC⟩
  · simp_rw [fun x => norm_asC (hf x)]
    by_contra hh
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (∑' g, (F g)^2).toReal
      (show (1 : ℝ) < 4 by norm_num)
    have hle : (sizeAt i : ENNReal) * (wt i)^2 ≤ ∑' g, (F g)^2 := by
      calc
        _ = ∑ _g ∈ t i, (wt i)^2 := by
          rw [Finset.sum_const, (ht i).1, (hs i).1, nsmul_eq_mul]
        _ ≤ ∑ g ∈ t i, (F g)^2 := by
          apply Finset.sum_le_sum
          intro g hg
          apply pow_le_pow_left₀ (zero_le)
          rw [← (ht i).2.1 g hg]
          exact ENNReal.le_tsum i
        _ ≤ _ := ENNReal.sum_le_tsum _
    rw [weightGrowth, ENNReal.ofReal_le_iff_le_toReal hh] at hle
    linarith [show 0 ≤ (4 : ℝ)^i by positivity]

end LabelTest

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61091.main) := by
  intro h
  obtain ⟨c, h₁, h₂⟩ := LabelTest.diagonal
  exact LabelTest.noIndicator h₂ (h c.Quotient (LabelTest.series h₁))
