import OMAStatements.S_mo_95575_c2

namespace OMA.P_mo_95575_c2
open OMA.S_mo_95575_c2 Set

variable {S T : Type*} [Semigroup S] [Semigroup T]

theorem mm {A B C : Pow S} {a b : S} (h : A * B = C) (ha : a ∈ A.1) (hb : b ∈ B.1) :
    a * b ∈ C.1 :=
  h ▸ mem_image2_of_mem ha hb

def sg (a : S) : Pow S := ⟨{a}, a, rfl⟩

theorem eq_sg {A : Pow S} {a : S} (h : ∀ x ∈ A.1, x = a) : A = sg a :=
  Subtype.ext (A.2.subset_singleton_iff.1 h)

theorem sg_mul (a b : S) : sg a * sg b = sg (a * b) :=
  Subtype.ext image2_singleton

theorem sg_inj {a b : S} (h : sg a = sg b) : a = b :=
  singleton_injective (congrArg (·.1) h)

/-- the two-sided absorber -/
def Abs (A B : Pow S) : Prop :=
  A * B = B ∧ B * A = B ∧ (∀ X, A * X = B → X = B) ∧ (∀ X, X * A = B → X = B)

/-- one side of the absorber lemma, for any associative operation -/
theorem half (m : S → S → S) (hm : ∀ a b c, m (m a b) c = m a (m b c)) {A X : Set S}
    (hA : image2 m A A = A) (hX : image2 m A X = X)
    (hu : ∀ Y : Set S, image2 m A Y = X → Y.Nonempty → Y = X) {y : S} (hy : y ∈ X) :
    (∀ a ∈ A, m a y = y) ∧ ∀ Z : Set S, Z.Nonempty → image2 m A Z = {y} → Z = {y} := by
  have L : ∀ a ∈ A, ∀ x ∈ X, m a x = x := fun a ha x hx => by
    by_contra hne
    have hZ : image2 m A (X \ {m a x}) = X := by
      refine le_antisymm ((image2_subset_left sdiff_subset).trans hX.le) fun w hw => ?_
      obtain ⟨b, hb, v, hv, rfl⟩ := hX.ge hw
      by_cases h : v = m a x
      · rw [h, ← hm]
        exact mem_image2_of_mem (hA.le (mem_image2_of_mem hb ha)) ⟨hx, Ne.symm hne⟩
      · exact mem_image2_of_mem hb ⟨hv, h⟩
    exact ((hu _ hZ ⟨x, hx, Ne.symm hne⟩).ge (hX.le (mem_image2_of_mem ha hx))).2 rfl
  refine ⟨(L · · y hy), fun Z hZ h => hZ.subset_singleton_iff.1 fun z hz => ?_⟩
  have hW : X ∪ Z = X := hu _ (by simp [image2_union_right, hX, h, hy]) ⟨y, Or.inl hy⟩
  obtain ⟨a, ha, -⟩ := hX.ge hy
  exact (L a ha z (hW.le (Or.inr hz))).symm.trans (h.le (mem_image2_of_mem ha hz))

theorem lem2 {A X : Pow S} (hA : A * A = A) (h : Abs A X) {y : S} (hy : y ∈ X.1) :
    Abs A (sg y) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have p := half (· * ·) mul_assoc (congrArg (·.1) hA) (congrArg (·.1) h1)
    (fun Y e hY => congrArg (·.1) (h3 ⟨Y, hY⟩ (Subtype.ext e))) hy
  have q := half (fun a b => b * a) (fun a b c => (mul_assoc c b a).symm)
    ((image2_swap ..).trans (congrArg (·.1) hA)) ((image2_swap ..).trans (congrArg (·.1) h2))
    (fun Y e hY => congrArg (·.1) (h4 ⟨Y, hY⟩ (Subtype.ext ((image2_swap ..).trans e)))) hy
  refine ⟨eq_sg ?_, eq_sg ?_, fun Z hZ => Subtype.ext (p.2 _ Z.2 (congrArg (·.1) hZ)),
    fun Z hZ => Subtype.ext (q.2 _ Z.2 ((image2_swap ..).trans (congrArg (·.1) hZ)))⟩
  · rintro _ ⟨a, ha, _, rfl, rfl⟩
    exact p.1 a ha
  · rintro _ ⟨_, rfl, a, ha, rfl⟩
    exact q.1 a ha

theorem passoc (A B C : Pow S) : A * B * C = A * (B * C) :=
  Subtype.ext (image2_assoc mul_assoc)

theorem lem3 {B E : Pow S} (hB : B * B = B) (hE : E * E = E) (h : Abs B E)
    (hall : ∀ X, Abs B X → E * X * E = X) : ∃ p, E = sg p := by
  have key : ∀ y ∈ E.1, E * sg y = sg y ∧ sg y * E = sg y := fun y hy => by
    rw [← hall _ (lem2 hB h hy)]
    exact ⟨by rw [passoc, ← passoc, hE], by rw [passoc, hE]⟩
  obtain ⟨p, hp⟩ := E.2
  exact ⟨p, eq_sg fun x hx => (Eq.symm (mm (key x hx).2 rfl hp)).trans (mm (key p hp).1 hx rfl)⟩

theorem idl {e : S} (he : e * e = e) (z : S) : e * (e * z) = e * z := by rw [← mul_assoc, he]

theorem idem_mul (hS : IsInverse S) {e f : S} (he : e * e = e) (hf : f * f = f) :
    e * f * (e * f) = e * f := by
  obtain ⟨x, ⟨h1, h2⟩, hu⟩ := hS (e * f)
  simp only [mul_assoc] at h1 h2
  have h2' (z : S) : x * (e * (f * (x * z))) = x * z := by
    rw [← mul_assoc f, ← mul_assoc e, ← mul_assoc x, h2]
  have hx : f * (x * e) = x := hu _ (by simp [mul_assoc, idl he, idl hf, h1, h2'])
  have hxx : x * x = x := by rw [← hx]; simp only [mul_assoc, h2']
  have : e * f = x := (hS x).unique (by simp [mul_assoc, h1, h2]) (by simp [hxx])
  rw [this, hxx]

theorem idem_comm (hS : IsInverse S) {e f : S} (he : e * e = e) (hf : f * f = f) :
    e * f = f * e := by
  have h1 := idem_mul hS he hf
  have h2 := idem_mul hS hf he
  exact (hS (e * f)).unique (by simp [h1]) (by simp_all [mul_assoc, idl he, idl hf])

theorem cL {f e : S} (y : S) (hf : f * f = f) (h1 : f * y = e) (h2 : f * e = f) : f = e := by
  rw [← h2, ← h1, ← mul_assoc, hf]

theorem cR {f e : S} (y : S) (hf : f * f = f) (h1 : y * f = e) (h2 : e * f = f) : f = e := by
  rw [← h2, ← h1, mul_assoc, hf]

theorem lem4 (hS : IsInverse S) {e : S} (he : e * e = e) :
    ∃ A : Pow S, A * A = A ∧ Abs A (sg e) ∧ ∀ X, Abs A X → sg e * X * sg e = X := by
  let A : Pow S := ⟨{a | a * a = a ∧ e * a = e}, e, he, he⟩
  have heA : e ∈ A.1 := ⟨he, he⟩
  have hA : A * A = A := Subtype.ext (le_antisymm
    (image2_subset_iff.2 fun a ha b hb => ⟨idem_mul hS ha.1 hb.1, by rw [← mul_assoc, ha.2, hb.2]⟩)
    fun x hx => ⟨x, hx, x, hx, hx.1⟩)
  refine ⟨A, hA, ⟨eq_sg ?_, eq_sg ?_, fun Y hY => eq_sg fun y hy => ?_,
    fun Y hY => eq_sg fun y hy => ?_⟩, fun X hX => ?_⟩
  · rintro _ ⟨a, ha, _, rfl, rfl⟩
    exact (idem_comm hS ha.1 he).trans ha.2
  · rintro _ ⟨_, rfl, a, ha, rfl⟩
    exact ha.2
  · obtain ⟨z, ⟨hz, -⟩, -⟩ := hS y
    have hf : y * z * (y * z) = y * z := by rw [← mul_assoc, hz]
    rw [← hz]
    exact mm hY ⟨hf, cL y (idem_mul hS he hf) (by rw [mul_assoc, hz]; exact mm hY heA hy)
      (by rw [idem_comm hS he hf, mul_assoc, he])⟩ hy
  · obtain ⟨z, ⟨hz, -⟩, -⟩ := hS y
    have hf : z * y * (z * y) = z * y := by rw [mul_assoc, ← mul_assoc y, hz]
    have hm := idem_comm hS he hf
    rw [← hz, mul_assoc]
    exact mm hY hy ⟨hf, hm.trans (cR y (idem_mul hS hf he)
      (by rw [← mul_assoc, ← mul_assoc, hz]; exact mm hY hy heA) (by rw [← hm, idl he]))⟩
  · rw [show sg e * X = X from Subtype.ext (image2_singleton_left.trans
      (EqOn.image_eq_self fun x hx => mm (lem2 hA hX hx).1 heA rfl))]
    exact Subtype.ext (image2_singleton_right.trans
      (EqOn.image_eq_self fun x hx => mm (lem2 hA hX hx).2.1 rfl heA))

theorem abs_map (Φ : Pow S ≃* Pow T) {A B : Pow S} (h : Abs A B) : Abs (Φ A) (Φ B) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by rw [← map_mul, h1], by rw [← map_mul, h2],
    Φ.surjective.forall.2 fun X hX => congrArg Φ (h3 _ (Φ.injective (by rwa [map_mul]))),
    Φ.surjective.forall.2 fun X hX => congrArg Φ (h4 _ (Φ.injective (by rwa [map_mul])))⟩

theorem map_idem (hS : IsInverse S) (Φ : Pow S ≃* Pow T) {e : S} (he : e * e = e) :
    ∃ p, Φ (sg e) = sg p := by
  obtain ⟨A, hA, h1, h2⟩ := lem4 hS he
  refine lem3 (B := Φ A) (by rw [← map_mul, hA]) (by rw [← map_mul, sg_mul, he])
    (abs_map Φ h1) (Φ.surjective.forall.2 fun X hX => ?_)
  rw [← map_mul, ← map_mul, h2 _ (by simpa using abs_map Φ.symm hX)]

theorem map_sg (hS : IsInverse S) (Φ : Pow S ≃* Pow T) (a : S) : ∃ p, Φ (sg a) = sg p := by
  obtain ⟨b, ⟨h1, h2⟩, -⟩ := hS a
  obtain ⟨p, hp⟩ := map_idem hS Φ (e := a * b) (by rw [← mul_assoc, h1])
  obtain ⟨q, hq⟩ := map_idem hS Φ (e := b * a) (by rw [← mul_assoc, h2])
  rw [← sg_mul, map_mul] at hp hq
  have h3 : Φ (sg a) * sg q = Φ (sg a) := by
    rw [← hq, ← map_mul, ← map_mul, sg_mul, sg_mul, ← mul_assoc, h1]
  obtain ⟨x0, hx0⟩ := (Φ (sg a)).2
  obtain ⟨y0, hy0⟩ := (Φ (sg b)).2
  refine ⟨p * x0, eq_sg fun x hx => ?_⟩
  have e2 : y0 * x0 = q := mm hq hy0 hx0
  rw [← h3] at hx
  obtain ⟨u, hu, _, rfl, rfl⟩ := hx
  have e1 : u * y0 = p := mm hp hu hy0
  rw [← e1, ← e2, mul_assoc]

end OMA.P_mo_95575_c2

open OMA.S_mo_95575_c2 OMA.P_mo_95575_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_95575_c2.main := by
  intro S T _ _ hS hT ⟨Φ⟩
  choose g hg using map_sg hS Φ
  choose f hf using map_sg hT Φ.symm
  exact ⟨⟨⟨g, f, fun a => sg_inj (by simp [← hf, ← hg]),
    fun y => sg_inj (by rw [← hg, ← hf, Φ.apply_symm_apply])⟩,
    fun a b => sg_inj (by simp [← hg, ← sg_mul])⟩⟩
