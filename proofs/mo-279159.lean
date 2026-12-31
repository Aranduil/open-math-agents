import OMAStatements.S_mo_279159
import Mathlib

namespace Disproof
open OMA.S_mo_279159
open scoped TensorProduct
noncomputable section

abbrev W (m : ℕ) := FreeGroup (Fin m)

abbrev Func (m : ℕ) := W m → ZMod 2

abbrev Space (m : ℕ) := Submodule (ZMod 2) (Func m)

def strand {G : Type} [Group G] (s : ℕ → G) (k : ℕ) : Subgroup G :=
  Subgroup.closure {g | ∃ i : ℕ, i + 1 < k ∧ g = s i}

def Artin {m : ℕ} (s : ℕ → MulAut (W m)) : Prop :=
  ∀ i j : Fin m, i.val + 1 = j.val →
    s i.val (FreeGroup.of i) = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ ∧
    s i.val (FreeGroup.of j) = FreeGroup.of i ∧
    ∀ k, k ≠ i → k ≠ j → s i.val (FreeGroup.of k) = FreeGroup.of k

def Braid {G : Type} [Group G] (s : ℕ → G) (m : ℕ) : Prop :=
  (∀ i, i + 2 < m → s i * s (i+1) * s i = s (i+1) * s i * s (i+1)) ∧
  (∀ i j, i + 1 < j → j + 1 < m → Commute (s i) (s j))

section

variable {m : ℕ}

private theorem auto_ext {a b : MulAut (W m)}
    (h : ∀ i : Fin m, a (FreeGroup.of i) = b (FreeGroup.of i)) : a = b := by
  apply MulEquiv.ext
  intro x
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of i => exact h i
  | inv_of i ih => rw [map_inv, map_inv, ih]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]

private def posSub (i j : Fin m) : W m →* W m :=
  FreeGroup.lift fun k => if k = i then FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹
    else if k = j then FreeGroup.of i else FreeGroup.of k

private def negSub (i j : Fin m) : W m →* W m :=
  FreeGroup.lift fun k => if k = i then FreeGroup.of j
    else if k = j then (FreeGroup.of j)⁻¹ * FreeGroup.of i * FreeGroup.of j else FreeGroup.of k

private def switchAut (i j : Fin m) (hne : i ≠ j) : MulAut (W m) where
  toFun := posSub i j
  invFun := negSub i j
  left_inv := by
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of k =>
      by_cases hk : k = i
      · subst k; simp [posSub, negSub, hne.symm]; try group
      by_cases h : k = j
      · subst k; simp [posSub, negSub, hne.symm]
      simp [posSub, negSub, hk, h]
    | inv_of i ih => simp only [map_inv, ih]
    | mul x y hx hy => simp only [map_mul, hx, hy]
  right_inv := by
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of k =>
      by_cases hk : k = i
      · subst k; simp [posSub, negSub, hne.symm]
      by_cases h : k = j
      · subst k; simp [posSub, negSub, hne.symm]; try group
      simp [posSub, negSub, hk, h]
    | inv_of i ih => simp only [map_inv, ih]
    | mul x y hx hy => simp only [map_mul, hx, hy]
  map_mul' := map_mul _

private def switches (m i : ℕ) : MulAut (W m) :=
  if h : i+1 < m then switchAut ⟨i, by omega⟩ ⟨i+1,h⟩ (by simp) else 1

private theorem switches_artin (m : ℕ) : Artin (switches m) := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩ (h : i+1 = j)
  subst j
  have e (k : Fin m) : switches m i (FreeGroup.of k) =
      posSub ⟨i,hi⟩ ⟨i+1,hj⟩ (FreeGroup.of k) := by
    unfold switches
    rw [dif_pos hj]
    rfl
  refine ⟨?_,?_,?_⟩
  · simp [e, posSub]
  · simp [e, posSub]
  · intro k h1 h2
    simp [e, posSub, h1, h2]

private theorem artin_braid {s : ℕ → MulAut (W m)} (h : Artin s) : Braid s m := by
  constructor
  · intro i hi
    let a : Fin m := ⟨i, by omega⟩
    let b : Fin m := ⟨i+1, by omega⟩
    let c : Fin m := ⟨i+2, hi⟩
    obtain ⟨ha,hb,hrest⟩ := h a b rfl
    obtain ⟨hb',hc',hrest'⟩ := h b c rfl
    have hc := hrest c (by intro he; have hk := congrArg Fin.val he; simp [a,c] at hk <;> omega) (by intro he; have hk := congrArg Fin.val he; simp [b,c] at hk <;> omega)
    have ha' := hrest' a (by intro he; have hk := congrArg Fin.val he; simp [a,b] at hk <;> omega) (by intro he; have hk := congrArg Fin.val he; simp [a,c] at hk <;> omega)
    change s a.val * s b.val * s a.val = s b.val * s a.val * s b.val
    apply auto_ext
    intro k
    by_cases hka : k = a
    · subst k
      simp only [MulAut.mul_apply, map_mul, map_inv, ha,hb,hc,ha',hb',hc']
      group
    by_cases hkb : k = b
    · subst k
      simp only [MulAut.mul_apply, map_mul, map_inv, ha,hb,hc,ha',hb',hc']
    by_cases hkc : k = c
    · subst k
      simp only [MulAut.mul_apply, ha,hb,hc,ha',hb',hc']
    simp only [MulAut.mul_apply, hrest k hka hkb, hrest' k hkb hkc]
  · intro i j hi hj
    let a : Fin m := ⟨i, by omega⟩
    let b : Fin m := ⟨i+1, by omega⟩
    let c : Fin m := ⟨j, by omega⟩
    let d : Fin m := ⟨j+1, hj⟩
    obtain ⟨ha,hb,hrest⟩ := h a b rfl
    obtain ⟨hc,hd,hrest'⟩ := h c d rfl
    have ac : a ≠ c := by intro he; have hk := congrArg Fin.val he; simp [a,c] at hk <;> omega
    have ad : a ≠ d := by intro he; have hk := congrArg Fin.val he; simp [a,d] at hk <;> omega
    have bc : b ≠ c := by intro he; have hk := congrArg Fin.val he; simp [b,c] at hk <;> omega
    have bd : b ≠ d := by intro he; have hk := congrArg Fin.val he; simp [b,d] at hk <;> omega
    have ha' := hrest' a ac ad
    have hb' := hrest' b bc bd
    have hc' := hrest c ac.symm bc.symm
    have hd' := hrest d ad.symm bd.symm
    change s a.val * s c.val = s c.val * s a.val
    apply auto_ext
    intro k
    by_cases hka : k = a
    · subst k; simp only [MulAut.mul_apply, map_mul, map_inv, ha,ha',hb']
    by_cases hkb : k = b
    · subst k; simp only [MulAut.mul_apply, hb,ha',hb']
    by_cases hkc : k = c
    · subst k; simp only [MulAut.mul_apply, map_mul, map_inv, hc,hc',hd']
    by_cases hkd : k = d
    · subst k; simp only [MulAut.mul_apply, hd,hc',hd']
    simp only [MulAut.mul_apply, hrest k hka hkb, hrest' k hkc hkd]

theorem artin_exists (m : ℕ) : ∃ s : ℕ → MulAut (W m), Artin s ∧ Braid s m :=
  ⟨switches m, switches_artin m, artin_braid (switches_artin m)⟩

end

def slide {G : Type} [Group G] (s : ℕ → G) (p : ℕ) : ℕ → G
  | 0 => 1
  | l+1 => slide s p l * if p ≤ l then s l else 1

def loopGen {G : Type} [Group G] (s : ℕ → G) (l p : ℕ) : G :=
  (slide s (p+1) l)⁻¹ * (s p)^2 * slide s (p+1) l

def loops {G : Type} [Group G] (s : ℕ → G) (l : ℕ) : Subgroup G :=
  Subgroup.closure {g | ∃ p < l, g = loopGen s l p}

section

variable {G : Type} [Group G] {s : ℕ → G} {m l p i : ℕ}

private theorem slide_nil (s : ℕ → G) (h : l ≤ p) : slide s p l = 1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [slide, if_neg (by omega), mul_one, ih (by omega)]

private theorem slide_first (s : ℕ → G) (h : p < l) :
    slide s p l = s p * slide s (p+1) l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases he : l = p
    · subst l
      rw [slide_nil s (show p+1 ≤ p+1 by omega), slide, slide_nil s (by omega),
        if_pos (by omega), one_mul, mul_one]
    simp only [slide, if_pos (show p ≤ l by omega), if_pos (show p+1 ≤ l by omega)]
    rw [ih (by omega), mul_assoc]

private theorem slide_early (hs : Braid s m) (hl : l+1 ≤ m) (hi : i+1 < p) :
    Commute (s i) (slide s p l) := by
  induction l with
  | zero => exact Commute.one_right _
  | succ l ih =>
    rw [slide]
    apply (ih (by omega)).mul_right
    split
    · exact hs.2 _ _ (by omega) (by omega)
    · exact Commute.one_right _

private theorem slide_late (hs : Braid s m) (hl : l+1 ≤ m) (hi : l < i) (him : i+1 < m) :
    Commute (s i) (slide s p l) := by
  induction l with
  | zero => exact Commute.one_right _
  | succ l ih =>
    rw [slide]
    apply (ih (by omega) (by omega)).mul_right
    split
    · exact (hs.2 _ _ (by omega) him).symm
    · exact Commute.one_right _

private theorem slide_pass (hs : Braid s m) (hl : l+1 ≤ m) (hp : p ≤ i) (hi : i+1 < l) :
    s (i+1) * slide s p l = slide s p l * s i := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases he : l = i+1
    · subst l
      rw [slide, if_pos (by omega), slide, if_pos hp]
      have hc := slide_late (p := p) (i := i+1) (l := i) hs (by omega) (by omega) (by omega)
      rw [← mul_assoc, ← mul_assoc, hc.eq, mul_assoc, mul_assoc, ← mul_assoc (s (i+1)) (s i), ← hs.1 i (by omega)]
      simp only [mul_assoc]
    rw [slide, if_pos (by omega), ← mul_assoc, ih (by omega) (by omega), mul_assoc,
      (hs.2 i l (by omega) (by omega)).eq, mul_assoc]

private theorem braid_two {a b : G} (h : a*b*a = b*a*b) :
    a * b^2 * a⁻¹ = b⁻¹ * a^2 * b ∧ Commute a (b^2 * (b⁻¹ * a^2 * b)) := by
  have he : a*b*a⁻¹ = b⁻¹*a*b := by
    calc
      _ = b⁻¹ * (b*a*b) * a⁻¹ := by group
      _ = _ := by rw [← h]; group
  constructor
  · calc
      _ = a*b*a⁻¹ * (a*b*a⁻¹) := by rw [pow_two]; group
      _ = _ := by rw [he, pow_two]; group
  · have e : b^2 * (b⁻¹ * a^2 * b) = b*a*a*b := by rw [pow_two a]; group
    rw [e]
    change a * (b*a*a*b) = b*a*a*b * a
    calc
      _ = a*b*a * (a*b) := by group
      _ = b*a*b * (a*b) := by rw [h]
      _ = b*a * (b*a*b) := by group
      _ = _ := by rw [← h]; group

private theorem loop_pair (hs : Braid s m) (hl : l+1 ≤ m) (hi : i+1 < l) :
    s i * loopGen s l (i+1) * (s i)⁻¹ = loopGen s l i ∧
      Commute (s i) (loopGen s l (i+1) * loopGen s l i) := by
  let t := slide s (i+2) l
  have hc : Commute (s i) t := slide_early hs hl (by omega)
  obtain ⟨ha,hb⟩ := braid_two (hs.1 i (by omega))
  have he : loopGen s l i = t⁻¹ * ((s (i+1))⁻¹ * s i ^ 2 * s (i+1)) * t := by
    unfold loopGen
    rw [slide_first s hi]
    change (s (i+1) * t)⁻¹ * _ * (s (i+1) * t) = _
    group
  rw [he]
  change s i * (t⁻¹ * s (i+1)^2 * t) * _ = _ ∧
    Commute (s i) ((t⁻¹ * s (i+1)^2 * t) * _)
  constructor
  · rw [← ha, ← mul_assoc, ← mul_assoc, hc.inv_right.eq, mul_assoc _ t, hc.inv_left.symm.eq]
    group
  · convert (hc.inv_right.mul_right hb).mul_right hc using 1 <;> first | rfl | group

private theorem loop_far (hs : Braid s m) (hl : l+1 ≤ m) (hi : i+1 < l)
    (hp : p < l) (h : p ≠ i) (h' : p ≠ i+1) : Commute (s i) (loopGen s l p) := by
  by_cases hpi : p < i
  · let t := slide s (p+1) l
    have ht : s (i+1) * t = t * s i := slide_pass hs hl (by omega) hi
    have hu : s i * t⁻¹ = t⁻¹ * s (i+1) := by
      calc
        _ = t⁻¹ * (t * s i) * t⁻¹ := by group
        _ = _ := by rw [← ht]; group
    have hc := (hs.2 p (i+1) (by omega) (by omega)).symm.pow_right 2
    change s i * (t⁻¹ * s p^2 * t) = (t⁻¹ * s p^2 * t) * s i
    rw [← mul_assoc, ← mul_assoc, hu, mul_assoc t⁻¹, hc.eq, ← mul_assoc, mul_assoc, ht]
    group
  · have hc : Commute (s i) (slide s (p+1) l) := slide_early hs hl (by omega)
    exact (hc.inv_right.mul_right ((hs.2 i p (by omega) (by omega)).pow_right 2)).mul_right hc

private theorem loop_mem (s : ℕ → G) (hp : p < l) : loopGen s l p ∈ loops s l :=
  Subgroup.subset_closure ⟨p, hp, rfl⟩

private theorem loops_normal (hs : Braid s m) (hl : l+1 ≤ m) :
    strand s l ≤ Subgroup.normalizer (loops s l) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨ha,hb⟩ := loop_pair hs hl hi
  have hi' : i < l := by omega
  let J := loops s l
  let f : G →* G := (MulAut.conj (s i)).toMonoidHom
  have h1 : f (loopGen s l (i+1)) = loopGen s l i := ha
  have h2 : f (loopGen s l (i+1) * loopGen s l i) = loopGen s l (i+1) * loopGen s l i :=
    hb.mul_inv_cancel
  have h3 : ∀ p < l, p ≠ i → p ≠ i+1 → f (loopGen s l p) = loopGen s l p :=
    fun _ hp h h' => (loop_far hs hl hi hp h h').mul_inv_cancel
  apply (Subgroup.mem_normalizer_iff_map_conj_eq (H := J) (g := s i)).mpr
  change J.map f = J
  apply le_antisymm
  · unfold J loops
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change f (loopGen s l p) ∈ J
    by_cases e : p = i
    · subst p
      rw [map_mul, h1] at h2
      apply (J.mul_mem_cancel_left (loop_mem s hi')).mp
      rw [h2]
      exact J.mul_mem (loop_mem s hi) (loop_mem s hi')
    by_cases e' : p = i+1
    · subst p; rw [h1]; exact loop_mem s hi'
    rw [h3 p hp e e']
    exact loop_mem s hp
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨p, hp, rfl⟩
    change loopGen s l p ∈ J.map f
    have h4 : loopGen s l i ∈ J.map f := ⟨_, loop_mem s hi, h1⟩
    by_cases e : p = i
    · subst p; exact h4
    by_cases e' : p = i+1
    · subst p
      apply ((J.map f).mul_mem_cancel_right h4).mp
      exact ⟨_, J.mul_mem (loop_mem s hi) (loop_mem s hi'), h2⟩
    exact ⟨_, loop_mem s hp, h3 p hp e e'⟩

private theorem comb_step (hs : Braid s m) (hl : l+1 ≤ m) (hi : i < l) (hp : p ≤ l) :
    ∃ a ∈ loops s l, ∃ c ∈ strand s l,
      s i * slide s p l = slide s (Equiv.swap i (i+1) p) l * a * c := by
  by_cases he : p = i
  · subst p
    refine ⟨_, loop_mem s hi, 1, (strand s l).one_mem, ?_⟩
    rw [Equiv.swap_apply_left, slide_first s hi]
    unfold loopGen
    rw [pow_two]
    group
  by_cases he' : p = i+1
  · subst p
    refine ⟨1, (loops s l).one_mem, 1, (strand s l).one_mem, ?_⟩
    rw [Equiv.swap_apply_right, slide_first s hi, mul_one, mul_one]
  rw [Equiv.swap_apply_of_ne_of_ne he he']
  by_cases h : i+1 < p
  · refine ⟨1, (loops s l).one_mem, s i, Subgroup.subset_closure ⟨i, by omega, rfl⟩, ?_⟩
    rw [mul_one, (slide_early hs hl h).eq]
  · obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    refine ⟨1, (loops s l).one_mem, s j, Subgroup.subset_closure ⟨j, by omega, rfl⟩, ?_⟩
    rw [mul_one, slide_pass hs hl (by omega : p ≤ j) hi]

private theorem comb_sign (hs : Braid s m) (hl : l+1 ≤ m) (hi : i < l) (hp : p ≤ l)
    {x : G} (hx : x = s i ∨ x = (s i)⁻¹) :
    ∃ q ≤ l, ∃ a ∈ loops s l, ∃ c ∈ strand s l, x * slide s p l = slide s q l * a * c := by
  let q := Equiv.swap i (i+1) p
  have hq : q ≤ l := by unfold q; rw [Equiv.swap_apply_def]; split_ifs <;> omega
  refine ⟨q,hq,?_⟩
  rcases hx with rfl|rfl
  · exact comb_step hs hl hi hp
  obtain ⟨a,ha,c,hc,h⟩ := comb_step hs hl hi hq
  unfold q at h
  rw [Equiv.swap_apply_self] at h
  have hc' := (strand s l).inv_mem hc
  refine ⟨_, Subgroup.le_normalizer_iff.mp (loops_normal hs hl) _ hc' _
    ((loops s l).inv_mem ha), _, hc', ?_⟩
  change _ = slide s (Equiv.swap i (i+1) p) l * _ * _
  calc
    _ = (s i)⁻¹ * (slide s p l * a * c) * c⁻¹ * a⁻¹ := by group
    _ = _ := by rw [← h]; group

theorem comb (hs : Braid s m) (hl : l + 1 ≤ m) {g : G} (hg : g ∈ strand s (l+1)) :
    ∃ p ≤ l, ∃ a ∈ loops s l, ∃ c ∈ strand s l, g = slide s p l * a * c := by
  have step (i : ℕ) (hi : i+1 < l+1) (x : G) (hx : x = s i ∨ x = (s i)⁻¹)
      (y : G) (hy : ∃ p ≤ l, ∃ a ∈ loops s l, ∃ c ∈ strand s l, y = slide s p l * a * c) :
      ∃ p ≤ l, ∃ a ∈ loops s l, ∃ c ∈ strand s l, x * y = slide s p l * a * c := by
    obtain ⟨p,hp,a,ha,c,hc,rfl⟩ := hy
    obtain ⟨q,hq,b,hb,d,hd,e⟩ := comb_sign hs hl (by omega : i < l) hp hx
    refine ⟨q,hq,_,(loops s l).mul_mem hb
      (Subgroup.le_normalizer_iff.mp (loops_normal hs hl) _ hd _ ha),_,
      (strand s l).mul_mem hd hc,?_⟩
    rw [← mul_assoc, ← mul_assoc, e]
    group
  unfold strand at hg
  induction hg using Subgroup.closure_induction_left with
  | one =>
    exact ⟨l, le_rfl, 1, (loops s l).one_mem, 1, (strand s l).one_mem,
      by rw [slide_nil s le_rfl, mul_one, mul_one]⟩
  | mul_left x hx y _ ih =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact step i hi _ (Or.inl rfl) y ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact step i hi _ (Or.inr rfl) y ih

end

def act {m : ℕ} (s : MulAut (W m)) : Module.End (ZMod 2) (Func m) where
  toFun f x := f (s.symm x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diff {m : ℕ} (g : W m) : Module.End (ZMod 2) (Func m) where
  toFun f x := f (x*g) - f x
  map_add' f h := by
    funext x
    change f (x*g) + h (x*g) - (f x + h x) = f (x*g) - f x + (h (x*g) - h x)
    abel
  map_smul' c f := by funext x; exact (mul_sub c _ _).symm

def core {m : ℕ} (J : Subgroup (MulAut (W m))) (K : Space m) : Space m :=
  ⨅ g : J, K.comap (act g.val)

def tests (m L : ℕ) : Space m :=
  ⨅ i : Fin m, ⨅ w : Fin L → {j : Fin m // j ≠ i},
    LinearMap.ker ((List.ofFn fun k => diff (FreeGroup.of (w k).val)).prod)

def stepSpace {m : ℕ} (V : Space m) : Space m :=
  ⨅ g : W m, V.comap (diff g)

def level {m : ℕ} (C : Space m) : ℕ → Space m
  | 0 => ⊥
  | d+1 => stepSpace (level C d) ⊓ C

def stage {m : ℕ} (C : Space m) : ℕ → Space m
  | 0 => ⊥
  | d+1 => stepSpace (level C d)

def dimF {m : ℕ} (V : Space m) : ℝ := Module.finrank (ZMod 2) V

def cost {m : ℕ} (E K : Space m) : ℝ := dimF E - dimF (E ⊓ K)

def rate (m : ℕ) : ℝ := (m : ℝ) - 1/2

def factor (m k : ℕ) : ℝ := k.factorial * (2 * rate m)^k

structure Filtration {m : ℕ} (s : ℕ → MulAut (W m)) (E : ℕ → Space m) : Prop where
  zero : E 0 = ⊥
  mono : Monotone E
  fin : ∀ d, FiniteDimensional (ZMod 2) (E d)
  stable : ∀ d g, g ∈ strand s m → ∀ f ∈ E d, act g f ∈ E d
  lower : ∀ l < m, ∀ p < l, ∀ d, ∀ f ∈ E (d+1),
    act (loopGen s l p) f - f ∈ E d

private def moveEdge {m : ℕ} (u : Fin m → Func m) (i : Fin m) :
    Equiv.Perm (W m × ZMod 2) where
  toFun p := (p.1 * FreeGroup.of i, p.2 + u i p.1)
  invFun p := (p.1 * (FreeGroup.of i)⁻¹, p.2 - u i (p.1 * (FreeGroup.of i)⁻¹))
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem integrate {m : ℕ} (u : Fin m → Func m) (c : ZMod 2) :
    ∃! f : Func m, f 1 = c ∧ ∀ i, diff (FreeGroup.of i) f = u i := by
  let L := FreeGroup.lift fun i => (moveEdge u i)⁻¹
  let walk := fun x : W m => (L x)⁻¹
  have hv (x y : W m) (p : W m × ZMod 2) :
      walk (x*y) p = walk y (walk x p) := by
    unfold walk
    rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply]
  have vi (i : Fin m) : walk (FreeGroup.of i) = moveEdge u i := by
    unfold walk L
    rw [FreeGroup.lift_apply_of, inv_inv]
  have vf (x : W m) (p : W m × ZMod 2) : (walk x p).1 = p.1 * x := by
    induction x using FreeGroup.induction_on generalizing p with
    | C1 => simp [walk]
    | of i => rw [vi]; rfl
    | inv_of i ih =>
      unfold walk L
      rw [map_inv, inv_inv, FreeGroup.lift_apply_of]
      rfl
    | mul x y hx hy => rw [hv, hy, hx, mul_assoc]
  let f : Func m := fun x => (walk x (1,c)).2
  have h0 : f 1 = c := by unfold f walk; rw [map_one, inv_one]; rfl
  have h1 (i : Fin m) : diff (FreeGroup.of i) f = u i := by
    funext x
    change (walk (x * FreeGroup.of i) (1,c)).2 - (walk x (1,c)).2 = u i x
    rw [hv, vi]
    change (walk x (1,c)).2 + u i (walk x (1,c)).1 - (walk x (1,c)).2 = u i x
    rw [vf]
    simp
  refine ⟨f, ⟨h0,h1⟩, ?_⟩
  rintro g ⟨hg,hu⟩
  have step (x : W m) (i : Fin m) :
      g (x * FreeGroup.of i) - f (x * FreeGroup.of i) = g x - f x := by
    have he : g (x * FreeGroup.of i) - g x = f (x * FreeGroup.of i) - f x :=
      congrFun ((hu i).trans (h1 i).symm) x
    linear_combination he
  have all (y x : W m) : g (x*y) - f (x*y) = g x - f x := by
    induction y using FreeGroup.induction_on generalizing x with
    | C1 => simp
    | of i => exact step x i
    | inv_of i ih => simpa using (ih (x * (FreeGroup.of i)⁻¹)).symm
    | mul a b ha hb => rw [← mul_assoc, hb, ha]
  funext x
  apply sub_eq_zero.mp
  simpa [hg,h0] using all x 1

section

variable {m : ℕ} {C : Space m}

theorem mem_stepSpace {V : Space m} {f : Func m} :
    f ∈ stepSpace V ↔ ∀ g : W m, diff g f ∈ V := by
  simp only [stepSpace, Submodule.mem_iInf, Submodule.mem_comap]

theorem mem_level_succ {d : ℕ} {f : Func m} :
    f ∈ level C (d+1) ↔ (∀ g : W m, diff g f ∈ level C d) ∧ f ∈ C := by
  rw [level, Submodule.mem_inf, mem_stepSpace]

theorem level_succ_le (C : Space m) (d : ℕ) :
    level C d ≤ level C (d+1) := by
  induction d with
  | zero => rw [level]; exact bot_le
  | succ d ih =>
    intro f hf
    obtain ⟨a,b⟩ := mem_level_succ.mp hf
    exact mem_level_succ.mpr ⟨fun g => ih (a g), b⟩

theorem level_stage (C : Space m) (d : ℕ) : level C d ≤ stage C d := by
  cases d with
  | zero => exact le_rfl
  | succ d => rw [level,stage]; exact inf_le_left

theorem diff_level {f : Func m} {d : ℕ} (hf : f ∈ level C d) (g : W m) :
    diff g f ∈ level C d :=
  (mem_level_succ.mp (level_succ_le C d hf)).1 g

theorem shift_level {f : Func m} {d : ℕ} (hf : f ∈ level C d) (g : W m) :
    (fun x => f (x*g)) ∈ level C d := by
  have h := (level C d).add_mem (diff_level hf g) hf
  have e : diff g f + f = fun x => f (x*g) := by
    funext x
    change f (x*g) - f x + f x = f (x*g)
    abel
  rwa [e] at h

theorem mem_stage_mk {f : Func m} {d : ℕ} (hf : ∀ i, diff (FreeGroup.of i) f ∈ level C d) :
    f ∈ stage C (d+1) := by
  rw [stage,mem_stepSpace]
  intro x
  induction x using FreeGroup.induction_on with
  | C1 =>
    have e : diff 1 f = 0 := by
      funext x
      change f (x * 1) - f x = 0
      simp
    rw [e]
    exact (level C d).zero_mem
  | of i => exact hf i
  | inv_of i ih =>
    have e : diff (FreeGroup.of i)⁻¹ f = -(fun t => diff (FreeGroup.of i) f (t * (FreeGroup.of i)⁻¹)) := by
      funext t
      change f (t * (FreeGroup.of i)⁻¹) - f t =
        -(f (t * (FreeGroup.of i)⁻¹ * FreeGroup.of i) - f (t * (FreeGroup.of i)⁻¹))
      rw [inv_mul_cancel_right]
      abel
    rw [e]
    exact (level C d).neg_mem (shift_level ih _)
  | mul a b ha hb =>
    have e : diff (a*b) f = diff a f + (fun t => diff b f (t*a)) := by
      funext t
      change f (t*(a*b)) - f t = f (t*a) - f t + (f (t*a*b) - f (t*a))
      rw [mul_assoc]
      abel
    rw [e]
    exact (level C d).add_mem ha (shift_level hb _)

private def recordDiff (C : Space m) (d : ℕ) :
    stage C (d+1) →ₗ[ZMod 2] (ZMod 2 × (Fin m → level C d)) where
  toFun f := (f.val 1, fun i => ⟨diff (FreeGroup.of i) f.val, mem_stepSpace.mp
    (show f.val ∈ stepSpace (level C d) from f.property) _⟩)
  map_add' f g := by
    apply Prod.ext
    · rfl
    · funext i
      apply Subtype.ext
      exact map_add (diff (FreeGroup.of i)) f.val g.val
  map_smul' c f := by
    apply Prod.ext
    · rfl
    · funext i
      apply Subtype.ext
      exact map_smul (diff (FreeGroup.of i)) c f.val

private theorem record_bij (C : Space m) (d : ℕ) :
    Function.Bijective (recordDiff C d) := by
  constructor
  · intro f g he
    have h0 : f.val 1 = g.val 1 := congrArg Prod.fst he
    have h1 (i : Fin m) : diff (FreeGroup.of i) f.val = diff (FreeGroup.of i) g.val :=
      congrArg (fun t : ZMod 2 × (Fin m → level C d) => (t.2 i).val) he
    apply Subtype.ext
    exact (integrate (fun i => diff (FreeGroup.of i) g.val) (g.val 1)).unique
      ⟨h0,h1⟩ ⟨rfl,fun _ => rfl⟩
  · rintro ⟨c,u⟩
    obtain ⟨f,⟨hc,hu⟩,_⟩ := integrate (fun i => (u i).val) c
    have hf : f ∈ stage C (d+1) :=
      mem_stage_mk (fun i => by rw [hu i]; exact (u i).property)
    refine ⟨⟨f,hf⟩, Prod.ext hc ?_⟩
    exact funext (fun i => Subtype.ext (hu i))

theorem dimensions (C : Space m) (d : ℕ) :
    FiniteDimensional (ZMod 2) (stage C d) ∧
    dimF (stage C (d+1)) = 1 + m * dimF (level C d) := by
  have hf (e : ℕ) : FiniteDimensional (ZMod 2) (stage C e) := by
    induction e with
    | zero => rw [stage]; infer_instance
    | succ e ih =>
      letI : FiniteDimensional (ZMod 2) (level C e) :=
        FiniteDimensional.of_injective (Submodule.inclusion (level_stage C e))
          (Submodule.inclusion_injective _)
      exact FiniteDimensional.of_injective (recordDiff C e) (record_bij C e).1
  refine ⟨hf d,?_⟩
  letI := hf d
  letI : FiniteDimensional (ZMod 2) (level C d) :=
    FiniteDimensional.of_injective (Submodule.inclusion (level_stage C d))
      (Submodule.inclusion_injective _)
  unfold dimF
  rw [(LinearEquiv.ofBijective (recordDiff C d) (record_bij C d)).finrank_eq,
    Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype]
  simp

end

section

variable {m : ℕ} {s : ℕ → MulAut (W m)}

theorem act_mul (a b : MulAut (W m)) (f : Func m) :
    act (a*b) f = act a (act b f) := rfl

theorem act_one (f : Func m) : act 1 f = f := rfl

theorem diff_act (a : MulAut (W m)) (g : W m) (f : Func m) :
    diff g (act a f) = act a (diff (a.symm g) f) := by
  funext x
  change f (a.symm (x*g)) - f (a.symm x) = f (a.symm x * a.symm g) - f (a.symm x)
  rw [map_mul]

theorem core_act {J : Subgroup (MulAut (W m))} {K : Space m} {a : MulAut (W m)}
    (ha : a ∈ J) {f : Func m} (hf : f ∈ core J K) : act a f ∈ core J K := by
  simp only [core, Submodule.mem_iInf, Submodule.mem_comap] at hf ⊢
  intro b
  exact hf ⟨_, J.mul_mem b.property ha⟩

theorem level_act {J : Subgroup (MulAut (W m))} {K : Space m} {a : MulAut (W m)}
    (ha : a ∈ J) {d : ℕ} {f : Func m} (hf : f ∈ level (core J K) d) :
    act a f ∈ level (core J K) d := by
  induction d generalizing f with
  | zero => simp only [level,Submodule.mem_bot] at hf ⊢; rw [hf,map_zero]
  | succ d ih =>
    obtain ⟨hd,hc⟩ := mem_level_succ.mp hf
    refine mem_level_succ.mpr ⟨fun g => ?_, core_act ha hc⟩
    rw [diff_act]
    exact ih (hd _)

theorem stage_act {J : Subgroup (MulAut (W m))} {K : Space m} {a : MulAut (W m)}
    (ha : a ∈ J) {d : ℕ} {f : Func m} (hf : f ∈ stage (core J K) d) :
    act a f ∈ stage (core J K) d := by
  cases d with
  | zero => simp only [stage,Submodule.mem_bot] at hf ⊢; rw [hf,map_zero]
  | succ d =>
    rw [stage,mem_stepSpace] at hf ⊢
    intro g
    rw [diff_act]
    exact level_act ha (hf _)

theorem strand_slide {G : Type} [Group G] (t : ℕ → G) (p l : ℕ) (hl : l < m) :
    slide t p l ∈ strand t m := by
  induction l with
  | zero => exact (strand t m).one_mem
  | succ l ih =>
    rw [slide]
    apply (strand t m).mul_mem (ih (by omega))
    split
    · exact Subgroup.subset_closure ⟨l,hl,rfl⟩
    · exact (strand t m).one_mem

theorem loop_in_strand {l p : ℕ} (hl : l < m) (hp : p < l) :
    loopGen s l p ∈ strand s m := by
  have h : s p ∈ strand s m := Subgroup.subset_closure ⟨p, by omega, rfl⟩
  have ht := strand_slide s (p+1) l hl
  rw [loopGen,pow_two]
  exact (strand s m).mul_mem ((strand s m).mul_mem ((strand s m).inv_mem ht)
    ((strand s m).mul_mem h h)) ht

private theorem square_abelian (hs : Artin s) {p : ℕ} (hp : p+1 < m)
    {A : Type} [CommGroup A] (φ : W m →* A) (x : W m) :
    φ ((s p ^ 2) x) = φ x := by
  let i : Fin m := ⟨p,by omega⟩
  let j : Fin m := ⟨p+1,hp⟩
  obtain ⟨hi,hj,hk⟩ := hs i j rfl
  change φ ((s i.val ^ 2) x) = φ x
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of k =>
    rw [pow_two, MulAut.mul_apply]
    have hconj (x y : W m) : φ (x*y*x⁻¹) = φ y := by
      rw [map_mul, map_mul, map_inv, mul_comm (φ x) (φ y), mul_inv_cancel_right]
    by_cases h : k = i
    · subst k
      rw [hi, map_mul (s i.val), map_mul (s i.val), map_inv (s i.val), hconj, hj]
    by_cases e : k = j
    · subst k
      rw [hj,hi,hconj]
    rw [hk k h e, hk k h e]
  | inv_of k ih => rw [map_inv, map_inv, map_inv, ih]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

private theorem loop_abelian (hs : Artin s) {l p : ℕ} (hl : l < m) (hp : p < l)
    {A : Type} [CommGroup A] (φ : W m →* A) (x : W m) :
    φ ((loopGen s l p).symm x) = φ x := by
  let t := slide s (p+1) l
  have h (y : W m) : φ ((loopGen s l p) y) = φ y := by
    have z := square_abelian hs (show p+1 < m by omega) (φ.comp t.symm.toMonoidHom) (t y)
    change φ (t.symm ((s p ^ 2) (t y))) = φ (t.symm (t y)) at z
    rw [MulEquiv.symm_apply_apply] at z
    exact z
  simpa using (h ((loopGen s l p).symm x)).symm

private theorem diff_mod_level {C : Space m} {d : ℕ} {f : Func m}
    (hf : f ∈ stage C (d+2)) (x y : W m) :
    diff (x*y) f - (diff x f + diff y f) ∈ level C d := by
  have h : diff y f ∈ level C (d+1) := mem_stepSpace.mp hf y
  have e : diff (x*y) f - (diff x f + diff y f) = diff x (diff y f) := by
    funext z
    change f (z * (x*y)) - f z - (f (z*x) - f z + (f (z*y) - f z)) =
      f (z*x*y) - f (z*x) - (f (z*y) - f z)
    rw [mul_assoc]
    abel
  rw [e]
  exact (mem_level_succ.mp h).1 x

private theorem loop_diff (hs : Artin s) {l p : ℕ} (hl : l < m) (hp : p < l)
    {C : Space m} {d : ℕ} {f : Func m} (hf : f ∈ stage C (d+2)) (g : W m) :
    diff ((loopGen s l p).symm g) f - diff g f ∈ level C d := by
  let φ : W m →* Multiplicative (Func m ⧸ level C d) :=
    { toFun := fun x => Multiplicative.ofAdd ((level C d).mkQ (diff x f))
      map_one' := by
        have e : diff 1 f = 0 := by
          funext z
          change f (z*1) - f z = 0
          simp
        rw [e,map_zero,ofAdd_zero]
      map_mul' := by
        intro x y
        rw [← ofAdd_add, ← map_add]
        exact congrArg Multiplicative.ofAdd ((Submodule.Quotient.eq _).mpr (diff_mod_level hf x y)) }
  exact (Submodule.Quotient.eq _).mp (Multiplicative.ofAdd.injective (loop_abelian hs hl hp φ g))

theorem filtered (hs : Artin s) (K : Space m) :
    Filtration s (stage (core (strand s m) K)) := by
  let C := core (strand s m) K
  refine ⟨rfl, monotone_nat_of_le_succ ?_, fun d => (dimensions C d).1,
    fun _ _ hg _ hf => stage_act hg hf, ?_⟩
  · intro d f hf
    cases d with
    | zero =>
      have h : f = 0 := (Submodule.mem_bot (ZMod 2)).mp hf
      rw [h]
      exact Submodule.zero_mem _
    | succ d =>
      rw [stage,mem_stepSpace] at hf ⊢
      exact fun g => level_succ_le _ _ (hf g)
  intro l hl p hp d f hf
  let a := loopGen s l p
  have ha : a ∈ strand s m := loop_in_strand hl hp
  induction d generalizing f with
  | zero =>
    rw [stage,mem_stepSpace] at hf
    have he (x : W m) : f x = f 1 := by
      have hz : diff x f = 0 := (Submodule.mem_bot (ZMod 2)).mp (hf x)
      have hh : f (1*x) - f 1 = 0 := congrFun hz 1
      simpa using sub_eq_zero.mp hh
    have e : act a f = f := by
      funext x
      exact (he _).trans (he _).symm
    change act a f - f ∈ _
    rw [e,sub_self]
    exact Submodule.zero_mem _
  | succ d ih =>
    rw [stage,mem_stepSpace]
    intro g
    have h : diff (a.symm g) f ∈ level C (d+1) := mem_stepSpace.mp hf _
    have h' : act a (diff (a.symm g) f) - diff (a.symm g) f ∈ level C d := by
      have hh := ih _ (level_stage C _ h)
      cases d with
      | zero => exact hh
      | succ d =>
        have hc : diff (a.symm g) f ∈ C := (mem_level_succ.mp h).2
        exact ⟨hh, C.sub_mem (core_act ha hc) hc⟩
    rw [map_sub,diff_act]
    have hsum := (level C d).add_mem h' (loop_diff hs hl hp hf g)
    have e (x y z : Func m) : x - y + (y - z) = x - z := by abel
    rw [e] at hsum
    exact hsum

end

section

variable {m : ℕ}

private abbrev obstruction (E K : Space m) := E ⧸ (K.comap E.subtype)

private theorem cond_cost (E K : Space m) [FiniteDimensional (ZMod 2) E] :
    (Module.finrank (ZMod 2) (obstruction E K) : ℝ) = cost E K := by
  let J := K.comap E.subtype
  let e : J ≃ₗ[ZMod 2] (E ⊓ K : Space m) :=
    { toFun := fun f => ⟨f.val.val, f.val.property, f.property⟩
      invFun := fun f => ⟨⟨f.val, f.property.1⟩, f.property.2⟩
      left_inv := by intro; rfl
      right_inv := by intro; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h := Submodule.finrank_quotient_add_finrank J
  rw [e.finrank_eq] at h
  unfold cost dimF
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

private theorem cost_bound {E K : Space m} [FiniteDimensional (ZMod 2) E]
    {Z : Type} [AddCommGroup Z] [Module (ZMod 2) Z] [FiniteDimensional (ZMod 2) Z]
    (F : E →ₗ[ZMod 2] Z) (hF : ∀ x, F x = 0 → x.val ∈ K) :
    cost E K ≤ Module.finrank (ZMod 2) Z := by
  rw [← cond_cost]
  have h₁ : LinearMap.ker F ≤ K.comap E.subtype := fun x hx => hF x (LinearMap.mem_ker.mp hx)
  have h₂ := Submodule.finrank_mono h₁
  have h₃ := (LinearMap.range F).finrank_le
  have h₄ := F.finrank_range_add_finrank_ker
  have h₅ := Submodule.finrank_quotient_add_finrank (K.comap E.subtype)
  unfold obstruction
  exact_mod_cast (show Module.finrank (ZMod 2) (E ⧸ K.comap E.subtype) ≤
    Module.finrank (ZMod 2) Z by omega)

private def detector {E V : Space m} (K : Space m) (F : Module.End (ZMod 2) (Func m))
    (h : ∀ x ∈ E, F x ∈ V) : E →ₗ[ZMod 2] obstruction V K :=
  (K.comap V.subtype).mkQ.comp
    (LinearMap.codRestrict V (F.comp E.subtype) (fun x => h x.val x.property))

private theorem detector_zero {E V : Space m} {K : Space m} {F : Module.End (ZMod 2) (Func m)}
    {h : ∀ x ∈ E, F x ∈ V} {x : E} (hx : detector K F h x = 0) : F x.val ∈ K := by
  let y : V := ⟨F x.val, h _ x.property⟩
  have hy : (Submodule.Quotient.mk y : V ⧸ K.comap V.subtype) = 0 := hx
  have hz : y ∈ K.comap V.subtype := (Submodule.Quotient.mk_eq_zero _).mp hy
  exact hz

theorem mem_core {J : Subgroup (MulAut (W m))} {K : Space m} {f : Func m} :
    f ∈ core J K ↔ ∀ a ∈ J, act a f ∈ K := by
  simp only [core, Submodule.mem_iInf, Submodule.mem_comap]
  exact ⟨fun h a ha => h ⟨a,ha⟩, fun h a => h _ a.property⟩

private theorem loop_core {s : ℕ → MulAut (W m)} {l : ℕ} {K : Space m} {f : Func m}
    (hk : f ∈ K) (h : ∀ p < l, act (loopGen s l p) f - f ∈ core (loops s l) K) :
    f ∈ core (loops s l) K := by
  let J := core (loops s l) K
  have step (a : MulAut (W m)) (ha : a ∈ loops s l) : act a f - f ∈ J := by
    unfold loops at ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨p,hp,rfl⟩ := ha
      exact h _ hp
    | one => rw [act_one, sub_self]; exact J.zero_mem
    | mul a b ha hb ia ib =>
      have x : act a (act b f - f) ∈ J := core_act ha ib
      rw [map_sub, ← act_mul] at x
      have e : act (a*b) f - f = (act (a*b) f - act a f) + (act a f - f) := by abel
      rw [e]
      exact J.add_mem x ia
    | inv a ha ia =>
      have x : act a⁻¹ (act a f - f) ∈ J := core_act ((loops s l).inv_mem ha) ia
      rw [map_sub, ← act_mul, inv_mul_cancel, act_one] at x
      have e : act a⁻¹ f - f = -(f - act a⁻¹ f) := by abel
      rw [e]
      exact J.neg_mem x
  apply mem_core.mpr
  intro a ha
  have t := mem_core.mp (step a ha) _ ((loops s l).one_mem)
  rw [act_one] at t
  exact (K.sub_mem_iff_left hk).mp t

private theorem fin_copies (l : ℕ) (B : Type) [AddCommGroup B] [Module (ZMod 2) B]
    [FiniteDimensional (ZMod 2) B] :
    Module.finrank (ZMod 2) (Fin l → B) = l * Module.finrank (ZMod 2) B := by
  rw [Module.finrank_pi_fintype]
  simp

theorem loop_cost {s : ℕ → MulAut (W m)} {E : ℕ → Space m}
    (h : Filtration s E) {l : ℕ} (hl : l < m) (K : Space m) (d : ℕ) :
    cost (E (d+1)) (core (loops s l) K) ≤
    cost (E (d+1)) K + l * cost (E d) (core (loops s l) K) := by
  let J := core (loops s l) K
  letI := h.fin (d+1)
  letI := h.fin d
  let F : Fin l → E (d+1) →ₗ[ZMod 2] obstruction (E d) J :=
    fun p => detector J (act (loopGen s l p.val) - LinearMap.id)
      (h.lower l hl p.val p.isLt d)
  let P := (K.comap (E (d+1)).subtype).mkQ.prod (LinearMap.pi F)
  have hP (x : E (d+1)) (hx : P x = 0) : x.val ∈ J := by
    have hx₁ : x.val ∈ K :=
      (Submodule.Quotient.mk_eq_zero (p := K.comap (E (d+1)).subtype) (x := x)).mp
        (congrArg Prod.fst hx)
    apply loop_core hx₁
    intro p hp
    have x0 : F ⟨p,hp⟩ x = 0 := congrFun (congrArg Prod.snd hx) ⟨p,hp⟩
    exact detector_zero (h := h.lower l hl p hp d) (F := act (loopGen s l p) - LinearMap.id)
      (x := x) (K := J) x0
  refine (cost_bound P hP).trans_eq ?_
  rw [Module.finrank_prod, fin_copies, Nat.cast_add, Nat.cast_mul]
  rw [cond_cost, cond_cost]

private theorem cost_slides {s : ℕ → MulAut (W m)} {E : ℕ → Space m} (hs : Braid s m)
    (h : Filtration s E) {l : ℕ} (hl : l < m) (K : Space m) (d : ℕ) :
    cost (E d) (core (strand s (l+1)) K) ≤
    (l+1 : ℕ) * cost (E d) (core (loops s l) (core (strand s l) K)) := by
  let J := core (loops s l) (core (strand s l) K)
  letI := h.fin d
  have hu (p : ℕ) := h.stable d _ ((strand s m).inv_mem (strand_slide s p l hl))
  let F : Fin (l+1) → E d →ₗ[ZMod 2] obstruction (E d) J :=
    fun p => detector J (act (slide s p.val l)⁻¹) (hu p.val)
  have hP (x : E d) (hx : LinearMap.pi F x = 0) : x.val ∈ core (strand s (l+1)) K := by
    apply mem_core.mpr
    intro g hg
    obtain ⟨p,hp,a,ha,c,hc,e⟩ := comb hs hl ((strand s (l+1)).inv_mem hg)
    have x0 : F ⟨p,by omega⟩ x = 0 := congrFun hx ⟨p,by omega⟩
    have xv : act (slide s p l)⁻¹ x.val ∈ J :=
      detector_zero (h := hu p) (x := x) (K := J) (F := act (slide s p l)⁻¹) x0
    have x1 := mem_core.mp xv _ ((loops s l).inv_mem ha)
    have x2 := mem_core.mp x1 _ ((strand s l).inv_mem hc)
    rw [← act_mul, ← act_mul, ← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, ← e, inv_inv] at x2
    exact x2
  refine (cost_bound (LinearMap.pi F) hP).trans_eq ?_
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
  rw [cond_cost]

end

private theorem iter_cost {m : ℕ} {s : ℕ → MulAut (W m)} {E : ℕ → Space m}
    (h : Filtration s E) (K : Space m) {l : ℕ} (hl : l < m)
    {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (hc : ∀ e ≤ d, cost (E e) K ≤ M * rate m ^ e) :
    ∀ e ≤ d, cost (E e) (core (loops s l) K) ≤ 2 * rate m * M * rate m ^ e := by
  have hℓ : (l : ℝ) + 1 ≤ m := by exact_mod_cast hl
  have hb : 0 < rate m := by unfold rate; linarith
  intro e
  induction e with
  | zero =>
    intro _
    rw [h.zero]
    have z : cost (⊥ : Space m) (core (loops s l) K) = 0 := by simp [cost]
    rw [z]
    positivity
  | succ e ih =>
    intro he
    refine (loop_cost h hl K e).trans ?_
    refine (add_le_add (hc _ he) (mul_le_mul_of_nonneg_left (ih (by omega))
      (by positivity : 0 ≤ (l : ℝ)))).trans ?_
    rw [pow_succ]
    have ha : 1 + 2 * (l : ℝ) ≤ 2 * rate m := by unfold rate; linarith
    have hmul := mul_le_mul_of_nonneg_right ha
      (by positivity : 0 ≤ M * rate m * rate m ^ e)
    linarith

theorem braid_cost {m : ℕ} (hm : 2 ≤ m) {s : ℕ → MulAut (W m)} (hs : Braid s m)
    {E : ℕ → Space m} (h : Filtration s E) (K : Space m)
    {d k : ℕ} (hk : k ≤ m) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ e ≤ d, cost (E e) K ≤ M * rate m ^ e) :
    ∀ e ≤ d, cost (E e) (core (strand s k) K) ≤ factor m k * M * rate m ^ e := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < rate m := by unfold rate; linarith
  induction k with
  | zero =>
    have h0 : strand s 0 = ⊥ := by
      unfold strand
      have z : {g | ∃ i : ℕ, i + 1 < 0 ∧ g = s i} = ∅ := by ext; simp
      rw [z,Subgroup.closure_empty]
    have he : core (strand s 0) K = K := by
      ext x
      rw [mem_core,h0]
      simp [act_one]
    rw [he]
    simpa [factor] using hc
  | succ k ih =>
    have h₀ : 0 ≤ factor m k * M := by unfold factor; positivity
    intro e he
    refine (cost_slides hs h hk K e).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (iter_cost h (core (strand s k) K) hk h₀ (ih (by omega)) e he)
      (by positivity : 0 ≤ ((k+1 : ℕ) : ℝ))).trans_eq ?_
    unfold factor
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

private theorem test_level {m e L : ℕ} {C : Space m} {f : Func m} (he : f ∈ stage C e)
    (hL : 0 < L) (w : Fin L → W m) :
    (List.ofFn fun k => diff (w k)).prod f ∈ level C (e-L) := by
  have down {a : ℕ} {x : Func m} (hx : x ∈ stage C a) (u : W m) :
      diff u x ∈ level C (a-1) := by
    cases a with
    | zero =>
      have ht : x = 0 := (Submodule.mem_bot (ZMod 2)).mp hx
      rw [ht,map_zero]
      exact Submodule.zero_mem _
    | succ a => exact mem_stepSpace.mp hx u
  induction L with
  | zero => omega
  | succ L ih =>
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply]
    cases L with
    | zero =>
      rw [List.ofFn_zero,List.prod_nil,Module.End.one_apply]
      exact down he _
    | succ L =>
      have h := ih (by omega) (fun i => w i.succ)
      have h' := down (level_stage C _ h) (w 0)
      rw [show e-(L+1)-1 = e-(L+1+1) by omega] at h'
      exact h'

theorem tests_cost {m L : ℕ} (hL : 0 < L) (C : Space m) (e : ℕ) :
    cost (stage C e) (tests m L) ≤
      m * ((m : ℝ) - 1)^L * dimF (level C (e-L)) := by
  letI := (dimensions C e).1
  letI := (dimensions C (e-L)).1
  letI : FiniteDimensional (ZMod 2) (level C (e-L)) :=
    FiniteDimensional.of_injective (Submodule.inclusion (level_stage C (e-L)))
      (Submodule.inclusion_injective _)
  let I := fun i : Fin m => Fin L → {j : Fin m // j ≠ i}
  let P := fun (i : Fin m) (w : I i) =>
    (List.ofFn fun k => diff (FreeGroup.of (w k).val)).prod
  let F : stage C e →ₗ[ZMod 2] ((i : Fin m) → I i → level C (e-L)) :=
    LinearMap.pi fun i => LinearMap.pi fun w =>
      LinearMap.codRestrict _ ((P i w).comp (stage C e).subtype)
        (fun x => test_level x.property hL (fun k => FreeGroup.of (w k).val))
  have hF (x : stage C e) (hx : F x = 0) : x.val ∈ tests m L := by
    simp only [tests, Submodule.mem_iInf, LinearMap.mem_ker]
    intro i w
    exact congrArg Subtype.val (congrFun (congrFun hx i) w)
  refine (cost_bound F hF).trans_eq ?_
  have cardI (i : Fin m) : Fintype.card (I i) = (m-1)^L := by
    unfold I
    rw [Fintype.card_fun,Fintype.card_fin]
    have ht := Fintype.card_subtype_compl (fun j : Fin m => j = i)
    simp at ht
    simpa [Ne] using congrArg (fun k : ℕ => k ^ L) ht
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, cardI,
    Fintype.card_fin, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  by_cases hm : 1 ≤ m
  · rw [Nat.cast_sub hm,Nat.cast_one]
    unfold dimF
    ring
  · have h : m = 0 := by omega
    simp [h]

def Cheap (m L : ℕ) : Prop :=
  0 < L ∧ m * factor m m * (((m : ℝ)-1) / rate m)^L ≤ ((m : ℝ)-rate m) / rate m

private theorem rate_facts {m : ℕ} (hm : 2 ≤ m) :
    0 < rate m ∧ 0 < (m : ℝ)-1 ∧ (m : ℝ)-1 < rate m ∧ rate m < m := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold rate
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

theorem choose_length {m : ℕ} (hm : 2 ≤ m) : ∃ L, Cheap m L := by
  obtain ⟨hb,h1,h2,h3⟩ := rate_facts hm
  have hm' : (0 : ℝ) < m := by linarith
  have hp : 0 < m * factor m m := by
    have h : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    unfold factor
    positivity
  let r := ((m : ℝ)-1) / rate m
  have hr : r < 1 := (div_lt_one hb).mpr h2
  have hr0 : 0 < r := div_pos h1 hb
  have hpos : 0 < ((m : ℝ)-rate m) / rate m / (m * factor m m) :=
    div_pos (div_pos (by linarith) hb) hp
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one hpos hr
  refine ⟨L+1, by omega, ?_⟩
  change m * factor m m * r^(L+1) ≤ _
  have hu : r^(L+1) < ((m : ℝ)-rate m) / rate m / (m * factor m m) := by
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_left hr.le (pow_nonneg hr0.le L)
    linarith
  exact ((lt_div_iff₀' hp).mp hu).le

private theorem prev_bound {b A : ℝ} (hb : 0 < b) (h : ℕ → ℝ) (d : ℕ)
    (hd : h d ≤ A * b^d) (hstep : ∀ i < d, 1 + b * h i ≤ h (i+1)) :
    ∀ e ≤ d, h e ≤ A * b^e := by
  induction d with
  | zero =>
    intro e he
    have : e = 0 := by omega
    rwa [this]
  | succ d ih =>
    intro e he
    by_cases h' : e = d + 1
    · rwa [h']
    refine ih ?_ (fun i hi => hstep i (by omega)) e (by omega)
    apply le_of_mul_le_mul_left _ hb
    rw [pow_succ] at hd
    linarith [hstep d (by omega)]

theorem growth {m L : ℕ} (hm : 2 ≤ m) {s : ℕ → MulAut (W m)}
    (hs : Artin s) (hb : Braid s m) (hL : Cheap m L) (d : ℕ) :
    let C := core (strand s m) (tests m L)
    1 + rate m * dimF (level C d) ≤ dimF (level C (d+1)) := by
  let C := core (strand s m) (tests m L)
  let h := fun e => dimF (level C e)
  change 1 + rate m * h d ≤ h (d+1)
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    obtain ⟨hp,h1,h2,h3⟩ := rate_facts hm
    have hn (e : ℕ) : 0 ≤ h e := by unfold h dimF; positivity
    let A := h d / rate m ^ d
    have hA : 0 ≤ A := by have := hn d; unfold A; positivity
    have ea : A * rate m ^ d = h d := div_mul_cancel₀ _ (pow_pos hp d).ne'
    have prev := prev_bound hp h d ea.ge ih
    let r := ((m : ℝ)-1) / rate m
    have hr : 0 < r := div_pos h1 hp
    let M := (m : ℝ) * r^L * A
    have hM : 0 ≤ M := by unfold M; positivity
    have est (e : ℕ) (he : e ≤ d+1) :
        cost (stage C e) (tests m L) ≤ M * rate m ^ e := by
      refine (tests_cost hL.1 C e).trans ?_
      by_cases heL : e < L
      · rw [show e-L = 0 by omega]
        have hz : dimF (level C 0) = 0 := by
          change (Module.finrank (ZMod 2) (⊥ : Space m) : ℝ) = 0
          exact_mod_cast (finrank_bot (ZMod 2) (Func m))
        rw [hz, mul_zero]
        exact mul_nonneg hM (pow_nonneg hp.le e)
      have hem : e-L ≤ d := by have := hL.1; omega
      refine (mul_le_mul_of_nonneg_left (prev _ hem)
        (by positivity : 0 ≤ (m : ℝ) * ((m : ℝ)-1)^L)).trans_eq ?_
      conv_rhs => rw [show e = e-L+L by omega, pow_add]
      unfold M r
      rw [div_pow]
      have hpL := pow_pos hp L
      field_simp
    have final := braid_cost hm hb (filtered hs (tests m L)) (tests m L)
      (k := m) le_rfl hM est (d+1) le_rfl
    have top : cost (stage C (d+1)) C ≤ ((m : ℝ) - rate m) * h d := by
      refine final.trans ?_
      calc
        factor m m * M * rate m ^ (d+1) =
            ((m : ℝ) * factor m m * r^L * rate m) * (A * rate m ^ d) := by
          unfold M
          rw [pow_succ]
          ring
        _ ≤ _ := by
          rw [ea]
          exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hL.2) (hn d)
    have idim : dimF (stage C (d+1)) = 1 + m * h d := (dimensions C d).2
    change dimF (stage C (d+1)) - h (d+1) ≤ _ at top
    linarith

def Small {m : ℕ} {G : Type} [Group G] (s : ℕ → MulAut (W m))
    (q : W m →* G) (Q : ℕ) : Prop :=
  ∀ a ∈ strand s m, ∀ i : Fin m,
    let J := Subgroup.closure {g : G | ∃ j : Fin m, j ≠ i ∧ g = q (a (FreeGroup.of j))}
    Finite J ∧ Nat.card J ≤ Q

section

variable {m : ℕ}

private abbrev pool (C : Space m) := ⨆ d, level C d

private theorem pool_mem {C : Space m} {f : Func m} :
    f ∈ pool C ↔ ∃ d, f ∈ level C d :=
  Submodule.mem_iSup_of_directed (level C) (monotone_nat_of_le_succ (level_succ_le C)).directed_le

private def translate (C : Space m) (x : W m) : Module.End (ZMod 2) (pool C) where
  toFun f := ⟨fun t => f.val (t*x), by
    obtain ⟨d,hd⟩ := pool_mem.mp f.property
    exact pool_mem.mpr ⟨d, shift_level hd x⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem tr_mul (C : Space m) (x y : W m) :
    translate C (x*y) = translate C x * translate C y := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext t
  change f.val (t*(x*y)) = f.val (t*x*y)
  rw [mul_assoc]

private theorem tr_one (C : Space m) : translate C 1 = 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext t
  change f.val (t*1) = f.val t
  rw [mul_one]

private def rho (C : Space m) : W m →* (Module.End (ZMod 2) (pool C))ˣ where
  toFun x := ⟨translate C x, translate C x⁻¹,
    by rw [← tr_mul, mul_inv_cancel, tr_one], by rw [← tr_mul, inv_mul_cancel, tr_one]⟩
  map_mul' x y := Units.ext (tr_mul C x y)
  map_one' := Units.ext (tr_one C)

private theorem inf_rho {C : Space m} (h : ∀ d : ℕ, (d : ℝ) ≤ dimF (level C d)) :
    Infinite (rho C).range := by
  constructor
  intro hfin
  letI := Fintype.ofFinite (rho C).range
  let k := Fintype.card (rho C).range
  let d := k+1
  let obs : level C d →ₗ[ZMod 2] ((rho C).range → ZMod 2) :=
    { toFun := fun f a => (a.val.val ⟨f.val,pool_mem.mpr ⟨d, f.property⟩⟩).val 1
      map_add' := by
        intro f g
        funext a
        let i := Submodule.inclusion (show level C d ≤ pool C from le_iSup (level C) d)
        change (a.val.val (i (f+g))).val 1 = (a.val.val (i f)).val 1 + (a.val.val (i g)).val 1
        rw [map_add,map_add]
        rfl
      map_smul' := by
        intro c f
        funext a
        let i := Submodule.inclusion (show level C d ≤ pool C from le_iSup (level C) d)
        change (a.val.val (i (c • f))).val 1 = c • (a.val.val (i f)).val 1
        rw [map_smul,map_smul]
        rfl }
  have hinj : Function.Injective obs := by
    intro f g he
    apply Subtype.ext
    funext x
    have hx : f.val (1*x) = g.val (1*x) := congrFun he ((rho C).rangeRestrict x)
    rwa [one_mul] at hx
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi] at hle
  have hd : d ≤ Module.finrank (ZMod 2) (level C d) := by
    have hd' := h d
    unfold dimF at hd'
    exact_mod_cast hd'
  have hk : k+1 ≤ k := hd.trans hle
  omega

private abbrev shortWords (ι : Type) (L : ℕ) := Σ j : Fin L, Fin j.val → ι

private def opWord {R ι : Type} [Monoid R] (a : ι → R) {l : ℕ} (w : Fin l → ι) :=
  (List.ofFn fun i => a (w i)).prod

private theorem short_bound {G R ι : Type} [Group G] [Ring R] [Algebra (ZMod 2) R]
    [Fintype ι] {L : ℕ} (hL : 0 < L) (u : G →* R) (hu : Function.Injective u) (g : ι → G)
    (hz : ∀ w : Fin L → ι, opWord (fun i => u (g i) - 1) w = 0) :
    let J := Subgroup.closure (Set.range g)
    Finite J ∧ Nat.card J ≤ (Nat.card (ZMod 2)) ^ Fintype.card (shortWords ι L) := by
  let a := fun i => u (g i) - 1
  let b : shortWords ι L → R := fun w => opWord a w.2
  let U := Submodule.span (ZMod 2) (Set.range b)
  have hf : FiniteDimensional (ZMod 2) U := FiniteDimensional.span_of_finite _ (Set.finite_range b)
  have fu : Finite U := Module.finite_of_finite (ZMod 2)
  have h1 : (1 : R) ∈ U := by
    apply Submodule.subset_span
    refine ⟨⟨⟨0,hL⟩,Fin.elim0⟩,?_⟩
    change (List.ofFn (fun i : Fin 0 => a (Fin.elim0 i))).prod = 1
    simp
  have hmul (i : ι) (x : R) (hx : x ∈ U) : a i * x ∈ U := by
    unfold U at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨⟨j,hj⟩,w⟩,rfl⟩ := hx
      change a i * opWord a (w : Fin j → ι) ∈ U
      have he : a i * opWord a w = opWord a (Fin.cons i w : Fin (j+1) → ι) := by
        simp [opWord, List.ofFn_succ]
      rw [he]
      by_cases heq : L = j+1
      · subst L
        rw [show opWord a (Fin.cons i w : Fin (j+1) → ι) = 0 from hz _]
        exact U.zero_mem
      exact Submodule.subset_span ⟨⟨⟨j+1,by omega⟩, Fin.cons i w⟩,rfl⟩
    | zero => rw [mul_zero]; exact U.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact U.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact U.smul_mem c hx
  have hstep (i : ι) (x : G) (hx : u x ∈ U) : u (g i * x) ∈ U := by
    have he : u (g i * x) = a i * u x + u x := by
      unfold a
      rw [map_mul,sub_mul,one_mul]
      abel
    rw [he]
    exact U.add_mem (hmul i _ hx) hx
  let S := {x : G // u x ∈ U}
  have fs : Finite S := Finite.of_injective (fun x : S => (⟨u x.val,x.property⟩ : U))
    (fun x y e => Subtype.ext (hu (congrArg Subtype.val e)))
  have hh (x : G) (hx : x ∈ Subgroup.closure (Set.range g)) : u x ∈ U := by
    induction hx using Subgroup.closure_induction_left with
    | one => rw [map_one]; exact h1
    | mul_left x hx y _ hy =>
      obtain ⟨i,rfl⟩ := hx
      exact hstep i y hy
    | inv_mul_cancel x hx y _ hy =>
      obtain ⟨i,rfl⟩ := hx
      let v : S → S := fun z => ⟨g i * z.val, hstep i z.val z.property⟩
      have hv : Function.Injective v := fun p q e =>
        Subtype.ext (mul_left_cancel (congrArg Subtype.val e : g i * p.val = g i * q.val))
      obtain ⟨z,hz'⟩ := Finite.surjective_of_injective hv ⟨y,hy⟩
      have he : g i * z.val = y := congrArg Subtype.val hz'
      rw [← he,inv_mul_cancel_left]
      exact z.property
  let J := Subgroup.closure (Set.range g)
  let v : J → U := fun x => ⟨u x.val,hh _ x.property⟩
  have hv : Function.Injective v := fun p q e => Subtype.ext (hu (congrArg Subtype.val e))
  refine ⟨Finite.of_injective v hv, (Nat.card_le_card_of_injective v hv).trans ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
  exact pow_le_pow_right₀ (show 1 ≤ Nat.card (ZMod 2) from Nat.card_pos) (finrank_range_le_card b)

end

section

variable {m : ℕ}

private theorem word_shift (C : Space m) (a : MulAut (W m)) (f : pool C)
    {k : ℕ} (w : Fin k → W m) :
    act a⁻¹ ((opWord (fun x => translate C (a x) - 1) w f).val) =
    opWord diff w (act a⁻¹ f.val) := by
  induction k with
  | zero => simp [opWord]
  | succ k ih =>
    let v := fun j : Fin k => w j.succ
    let y := opWord (fun x => translate C (a x) - 1) v f
    simp only [opWord, List.ofFn_succ, List.prod_cons, Module.End.mul_apply]
    change act a⁻¹ (diff (a (w 0)) y.val) = diff (w 0) (opWord diff v (act a⁻¹ f.val))
    rw [← ih v]
    have ha := diff_act a⁻¹ (w 0) y.val
    exact ha.symm

private theorem word_zero {s : ℕ → MulAut (W m)} {L : ℕ}
    {a : MulAut (W m)} (ha : a ∈ strand s m) (i : Fin m)
    (w : Fin L → {j : Fin m // j ≠ i}) :
    let C := core (strand s m) (tests m L)
    opWord (fun j : {j : Fin m // j ≠ i} =>
      translate C (a (FreeGroup.of j.val)) - 1) w = 0 := by
  let C := core (strand s m) (tests m L)
  apply LinearMap.ext
  intro f
  have hc : f.val ∈ C := by
    obtain ⟨d,hd⟩ := pool_mem.mp f.property
    exact (mem_level_succ.mp (level_succ_le C d hd)).2
  have ht := mem_core.mp hc _ ((strand s m).inv_mem ha)
  simp only [tests, Submodule.mem_iInf, LinearMap.mem_ker] at ht
  let v := fun j => FreeGroup.of (w j).val
  have e := word_shift C a f v
  have hz : opWord diff v (act a⁻¹ f.val) = 0 := ht i w
  rw [hz] at e
  have z := congrArg (act a) e
  rw [← act_mul,mul_inv_cancel,act_one,map_zero] at z
  exact Subtype.ext z

theorem group_model (hm : 2 ≤ m) {s : ℕ → MulAut (W m)}
    (hs : Artin s) (hb : Braid s m) :
    ∃ (G : Type) (_ : Group G) (q : W m →* G) (Q : ℕ),
      Infinite G ∧ Function.Surjective q ∧ Small s q Q := by
  obtain ⟨L,hL⟩ := choose_length hm
  let C := core (strand s m) (tests m L)
  let bound := fun i : Fin m => (Nat.card (ZMod 2)) ^
    Fintype.card (shortWords {j : Fin m // j ≠ i} L)
  refine ⟨(rho C).range, inferInstance, (rho C).rangeRestrict,
    ∑ i, bound i, inf_rho ?_, (rho C).rangeRestrict_surjective, ?_⟩
  · intro d
    induction d with
    | zero => simp [dimF]
    | succ d ih =>
      have hg : 1 + rate m * dimF (level C d) ≤ dimF (level C (d+1)) := growth hm hs hb hL d
      have hpos : 0 ≤ dimF (level C d) := by unfold dimF; positivity
      have hr : (1 : ℝ) ≤ rate m := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        unfold rate
        linarith
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right hr hpos]
  · intro a ha i
    let g := fun j : {j : Fin m // j ≠ i} =>
      (rho C).rangeRestrict (a (FreeGroup.of j.val))
    let u : (rho C).range →* Module.End (ZMod 2) (pool C) :=
      (Units.coeHom _).comp (rho C).range.subtype
    have hu : Function.Injective u := fun x y e => Subtype.ext (Units.ext e)
    have h := short_bound hL.1 u hu g (word_zero ha i)
    have he : {z | ∃ j : Fin m, j ≠ i ∧
        z = (rho C).rangeRestrict (a (FreeGroup.of j))} = Set.range g := by
      ext z
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨⟨j,hj⟩,rfl⟩
      · rintro ⟨j,rfl⟩
        exact ⟨j.val,j.property,rfl⟩
    dsimp only
    rw [he]
    exact ⟨h.1,h.2.trans (show bound i ≤ ∑ j, bound j from
      Finset.single_le_sum (fun j _ => Nat.zero_le (bound j)) (Finset.mem_univ i))⟩

end

structure Deletion (n m : ℕ) where
  Ω : Type
  s : ℕ → Equiv.Perm Ω
  ins : ℕ → Ω → Ω
  inj : ∀ j, Function.Injective (ins j)
  exchange : ∀ a b, a ≤ b → ins a ∘ ins b = ins (b+1) ∘ ins a
  allBraid : ∀ k, Braid s k
  fixed : ∀ u, s 0 (ins 0 (ins 0 u)) = ins 0 (ins 0 u)
  delete : ∀ h : Equiv.Perm Ω, h ∈ Subgroup.closure (Set.range s) → ∀ p,
    ∃ j, ∃ g ∈ Subgroup.closure (Set.range s), h ∘ ins j = ins p ∘ g
  detect : ∃ z : Ω, ∃ blank : Ω → ℕ → Prop,
    (∀ x, blank (ins 0 x) 0) ∧
    (∀ i j, blank (ins i z) j ↔ j = i) ∧
    (∀ i l j, blank (ins i (ins l z)) j ↔ j = i ∨ j = (if l < i then l else l+1)) ∧
    (∀ h ∈ Subgroup.closure (Set.range s), ∃ p : Equiv.Perm ℕ,
      ∀ x j, blank (h x) (p j) ↔ blank x j)
  shift : ∃ d : Subgroup.closure (Set.range s) →* Subgroup.closure (Set.range s),
    (∀ i (h : Subgroup.closure (Set.range s)), h.val = s i → (d h).val = s (i+1)) ∧
    ∀ (h : Subgroup.closure (Set.range s)) x, (d h).val (ins 0 x) = ins 0 (h.val x)
  small : Finite (strand s n)
  large : Infinite (strand s (m+1))

namespace Streams

private theorem finite_action {Ω C : Type} [Finite C] (s : ℕ → Equiv.Perm Ω) (n : ℕ)
    (code : Ω → Ω → C)
    (inj : ∀ x, ∀ g h : strand s n, code x (g.val x) = code x (h.val x) → g.val x = h.val x) :
    Finite (strand s n) := by
  let gate (i : Fin n) (b : Bool) := if b then s i.val else (s i.val)⁻¹
  let edges (x : Ω) (i : Fin n) (b : Bool) (u v : C) :=
    ∃ g : strand s n, code x (g.val x) = u ∧ code x (gate i b (g.val x)) = v
  let T := C × (Fin n → Bool → C → C → Prop)
  let table (x : Ω) : T := (code x x, edges x)
  have consistent (x y : Ω) (he : table x = table y)
      (g : Equiv.Perm Ω) (hg : g ∈ strand s n) : code x (g x) = code y (g y) := by
    have step (h : strand s n) (eq : code x (h.val x) = code y (h.val y))
        (i : Fin n) (b : Bool) : code x (gate i b (h.val x)) = code y (gate i b (h.val y)) := by
      have e : edges x = edges y := congrArg Prod.snd he
      have hm : edges x i b (code y (h.val y)) (code x (gate i b (h.val x))) := ⟨h,eq,rfl⟩
      rw [e] at hm
      obtain ⟨p,hp,heq⟩ := hm
      rw [inj y p h hp] at heq
      exact heq.symm
    unfold strand at hg
    induction hg using Subgroup.closure_induction_left with
    | one => exact congrArg Prod.fst he
    | mul_left a ha g hg ih =>
      obtain ⟨i,hi,rfl⟩ := ha
      exact step ⟨g,hg⟩ ih ⟨i,by omega⟩ true
    | inv_mul_cancel a ha g hg ih =>
      obtain ⟨i,hi,rfl⟩ := ha
      exact step ⟨g,hg⟩ ih ⟨i,by omega⟩ false
  let record (g : strand s n) (t : T) (v : C) := ∃ x, table x = t ∧ code x (g.val x) = v
  apply Finite.of_injective record
  intro g h eq
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have hm : record g (table x) (code x (g.val x)) := ⟨x,rfl,rfl⟩
  rw [eq] at hm
  obtain ⟨y,he,hv⟩ := hm
  exact inj x g h (hv.symm.trans (consistent y x he h.val h.property))

end Streams
namespace Streams

inductive Y (G : Type)
  | blank
  | actor (g : G)
  | mark (g : G)

open Y

variable {G : Type} [Group G]

def deg : Y G → G
  | actor g => g
  | _ => 1

def move (a : G) : Y G → Y G
  | blank => blank
  | actor g => actor (a*g*a⁻¹)
  | mark g => mark (a*g)

private theorem move_move (a b : G) (x : Y G) : move a (move b x) = move (a*b) x := by
  cases x <;> simp [move,mul_assoc]

private theorem move_one (x : Y G) : move 1 x = x := by
  cases x <;> simp [move]

private theorem deg_move (a : G) (x : Y G) : deg (move a x) = a * deg x * a⁻¹ := by
  cases x <;> simp [deg,move]

private theorem move_blank (a : G) (x : Y G) : move a x = blank ↔ x = blank := by
  cases x <;> simp [move]

abbrev SeqY (G : Type) := ℕ → Y G

def fwd (i : ℕ) (x : SeqY G) (j : ℕ) : Y G :=
  if j = i then move (deg (x i)) (x (i+1)) else if j = i+1 then x i else x j

def bwd (i : ℕ) (x : SeqY G) (j : ℕ) : Y G :=
  if j = i then x (i+1) else if j = i+1 then move (deg (x (i+1)))⁻¹ (x i) else x j

def put (i : ℕ) (x : SeqY G) (j : ℕ) : Y G :=
  if j < i then x j else if j = i then blank else x (j-1)

theorem bf (i : ℕ) (x : SeqY G) : bwd i (fwd i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [bwd,fwd]
  by_cases e : j = i+1
  · subst j; simp [bwd,fwd,move_move,move_one]
  simp [bwd,fwd,h,e]

theorem fb (i : ℕ) (x : SeqY G) : fwd i (bwd i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp [bwd,fwd,move_move,move_one]
  by_cases e : j = i+1
  · subst j; simp [bwd,fwd]
  simp [bwd,fwd,h,e]

private theorem seq_braid (i : ℕ) (x : SeqY G) :
    fwd i (fwd (i+1) (fwd i x)) = fwd (i+1) (fwd i (fwd (i+1) x)) := by
  funext j
  have ne : i ≠ i+1+1 := by omega
  by_cases h : j = i
  · subst j; simp [fwd,ne,ne.symm,move_move,deg_move,mul_assoc]
  by_cases e : j = i+1
  · subst j; simp [fwd,ne,ne.symm]
  by_cases u : j = i+2
  · subst j; simp [fwd,ne,ne.symm]
  simp [fwd,h,e,u]

private theorem seq_far {i j : ℕ} (h : i+1 < j) (x : SeqY G) :
    fwd i (fwd j x) = fwd j (fwd i x) := by
  funext k
  have a : i ≠ j := by omega
  have b : i ≠ j+1 := by omega
  have c : i+1 ≠ j := by omega
  have d : i+1 ≠ j+1 := by omega
  simp only [fwd, if_neg a, if_neg b, if_neg c, if_neg d, if_neg a.symm,
    if_neg b.symm, if_neg c.symm, if_neg d.symm]
  split_ifs <;> first | rfl | omega

private theorem put_inj (i : ℕ) : Function.Injective (put (G := G) i) := by
  intro x y h
  funext j
  by_cases e : j < i
  · simpa [put,e] using congrFun h j
  simpa [put,show ¬ j+1 < i by omega,show j+1 ≠ i by omega] using congrFun h (j+1)

private theorem put_swap {a b : ℕ} (hab : a ≤ b) (x : SeqY G) :
    put a (put b x) = put (b+1) (put a x) := by
  funext k
  simp only [put]
  split_ifs <;> first | rfl | omega

private theorem seq_blank (i j : ℕ) (x : SeqY G) :
    fwd i x (Equiv.swap i (i+1) j) = blank ↔ x j = blank := by
  by_cases h : j = i
  · subst j; simp [fwd]
  by_cases e : j = i+1
  · subst j; simp [fwd,move_blank]
  simp [Equiv.swap_apply_of_ne_of_ne h e,fwd,h,e]

end Streams
namespace Streams

open Y

variable {G : Type} [Group G]

private theorem pass_eq (i : ℕ) (x : SeqY G) :
    fwd i (put i x) = put (i+1) x := by
  funext k
  by_cases e : k = i
  · subst k; simp [put,fwd,deg,move_one]
  by_cases u : k = i+1
  · subst k; simp [put,fwd]
  simp only [fwd,if_neg e,if_neg u,put]
  split_ifs <;> first | rfl | omega

private theorem pass_succ (i : ℕ) (x : SeqY G) :
    fwd i (put (i+1) x) = put i x := by
  funext k
  by_cases e : k = i
  · subst k; simp [put,fwd,move]
  by_cases u : k = i+1
  · subst k; simp [put,fwd]
  simp only [fwd,if_neg e,if_neg u,put]
  split_ifs <;> first | rfl | omega

private theorem pass_lt {p i : ℕ} (hp : p < i) (x : SeqY G) :
    fwd i (put p x) = put p (fwd (i-1) x) := by
  funext k
  have h : i - 1 + 1 = i := by omega
  simp only [put,fwd,Nat.add_sub_cancel,h]
  split_ifs <;> first | rfl | omega

private theorem pass_gt {p i : ℕ} (hp : i+1 < p) (x : SeqY G) :
    fwd i (put p x) = put p (fwd i x) := by
  funext k
  simp only [put,fwd,if_pos hp,if_pos (show i < p by omega)]
  split_ifs <;> first | rfl | omega

structure Closed (P : SeqY G → Prop) : Prop where
  forward : ∀ i x, P x → P (fwd i x)
  backward : ∀ i x, P x → P (bwd i x)
  tail : ∀ x, P x → P (fun i => x (i+1))
  insert : ∀ i x, P x → P (put i x)
  allMark : P (fun _ => mark 1)

namespace Closed

variable {P : SeqY G → Prop} (C : Closed P)

def crossing (i : ℕ) : Equiv.Perm (Subtype P) where
  toFun x := ⟨fwd i x.val,C.forward i _ x.property⟩
  invFun x := ⟨bwd i x.val,C.backward i _ x.property⟩
  left_inv x := Subtype.ext (bf i x.val)
  right_inv x := Subtype.ext (fb i x.val)

def add (j : ℕ) (x : Subtype P) : Subtype P := ⟨put j x.val,C.insert j _ x.property⟩

abbrev groupOf := Subgroup.closure (Set.range C.crossing)

private theorem gen_mem (i : ℕ) : C.crossing i ∈ C.groupOf :=
  Subgroup.subset_closure ⟨i,rfl⟩

private theorem delete_gen (i p : ℕ) :
    ∃ g ∈ C.groupOf, C.crossing i ∘ C.add (Equiv.swap i (i+1) p) = C.add p ∘ g := by
  by_cases h : p = i
  · subst p
    rw [Equiv.swap_apply_left]
    exact ⟨1,one_mem _,funext fun x => Subtype.ext (pass_succ _ _)⟩
  by_cases e : p = i+1
  · subst p
    rw [Equiv.swap_apply_right]
    exact ⟨1,one_mem _,funext fun x => Subtype.ext (pass_eq _ _)⟩
  rw [Equiv.swap_apply_of_ne_of_ne h e]
  by_cases hp : p < i
  · exact ⟨_,C.gen_mem (i-1),funext fun x => Subtype.ext (pass_lt hp _)⟩
  exact ⟨_,C.gen_mem i,funext fun x => Subtype.ext (pass_gt (by omega) _)⟩

private theorem delete (h : Equiv.Perm (Subtype P)) (hh : h ∈ C.groupOf) (p : ℕ) :
    ∃ j, ∃ g ∈ C.groupOf, h ∘ C.add j = C.add p ∘ g := by
  unfold groupOf at hh
  induction hh using Subgroup.closure_induction_left generalizing p with
  | one => exact ⟨p,1,one_mem _,rfl⟩
  | mul_left a ha b hb ih =>
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨g,hg,eg⟩ := C.delete_gen i p
    obtain ⟨j,k,hk,ek⟩ := ih (Equiv.swap i (i+1) p)
    refine ⟨j,g*k,C.groupOf.mul_mem hg hk,funext fun x => ?_⟩
    exact (congrArg (C.crossing i) (congrFun ek x)).trans (congrFun eg (k x))
  | inv_mul_cancel a ha b hb ih =>
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨g,hg,eg⟩ := C.delete_gen i (Equiv.swap i (i+1) p)
    rw [Equiv.swap_apply_self] at eg
    obtain ⟨j,k,hk,ek⟩ := ih (Equiv.swap i (i+1) p)
    refine ⟨j,g⁻¹*k,C.groupOf.mul_mem (C.groupOf.inv_mem hg) hk,funext fun x => ?_⟩
    apply (C.crossing i).injective
    change C.crossing i ((C.crossing i).symm (b (C.add j x))) =
      C.crossing i (C.add p (g.symm (k x)))
    rw [Equiv.apply_symm_apply]
    have e := congrFun eg (g.symm (k x))
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at e
    exact (congrFun ek x).trans e.symm

end Closed
end Streams
namespace Streams.Closed

open Y

variable {G : Type} [Group G] {P : SeqY G → Prop} (C : Closed P)

private def drop (x : Subtype P) : Subtype P := ⟨fun i => x.val (i+1),C.tail _ x.property⟩

private def Lifts (g h : Equiv.Perm (Subtype P)) : Prop :=
  ∀ x, (h x).val 0 = x.val 0 ∧ C.drop (h x) = g (C.drop x)

private theorem lifts_gen (i : ℕ) : C.Lifts (C.crossing i) (C.crossing (i+1)) := by
  intro x
  constructor
  · change fwd (i+1) x.val 0 = _
    simp [fwd]
  · apply Subtype.ext
    funext k
    change fwd (i+1) x.val (k+1) = fwd i (fun j => x.val (j+1)) k
    simp [fwd]

private theorem lifts_mul {g h g' h' : Equiv.Perm (Subtype P)}
    (a : C.Lifts g h) (b : C.Lifts g' h') : C.Lifts (g*g') (h*h') := by
  intro x
  exact ⟨(a _).1.trans (b x).1,(a _).2.trans (congrArg g (b x).2)⟩

private theorem lifts_inv {g h : Equiv.Perm (Subtype P)}
    (a : C.Lifts g h) : C.Lifts g⁻¹ h⁻¹ := by
  intro x
  have e := a (h.symm x)
  rw [Equiv.apply_symm_apply] at e
  exact ⟨e.1.symm,((congrArg g.symm e.2).trans (g.symm_apply_apply _)).symm⟩

private theorem lift_exists (g : Equiv.Perm (Subtype P)) (hg : g ∈ C.groupOf) :
    ∃ h : C.groupOf, C.Lifts g h.val := by
  unfold groupOf at hg
  induction hg using Subgroup.closure_induction with
  | one => exact ⟨1,fun x => ⟨rfl,rfl⟩⟩
  | mem _ he =>
    obtain ⟨i,rfl⟩ := he
    exact ⟨⟨_,C.gen_mem _⟩,C.lifts_gen i⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := jh
    exact ⟨x*y,C.lifts_mul hx hy⟩
  | inv _ _ ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨x⁻¹,C.lifts_inv hx⟩

private theorem lifts_unique {g h k : Equiv.Perm (Subtype P)}
    (a : C.Lifts g h) (b : C.Lifts g k) : h = k := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  funext j
  cases j with
  | zero => exact (a x).1.trans (b x).1.symm
  | succ j => exact congrArg (fun y : Subtype P => y.val j) ((a x).2.trans (b x).2.symm)

private theorem shift :
    ∃ d : C.groupOf →* C.groupOf,
    (∀ i (h : C.groupOf), h.val = C.crossing i → (d h).val = C.crossing (i+1)) ∧
    ∀ (h : C.groupOf) x, (d h).val (C.add 0 x) = C.add 0 (h.val x) := by
  choose D hD using fun h : C.groupOf => C.lift_exists _ h.property
  let d : C.groupOf →* C.groupOf :=
    { toFun := D
      map_one' := Subtype.ext (C.lifts_unique (hD 1) (fun _ => ⟨rfl,rfl⟩))
      map_mul' := fun x y => Subtype.ext (C.lifts_unique (hD (x*y)) (C.lifts_mul (hD x) (hD y))) }
  refine ⟨d,?_,?_⟩
  · intro i h e
    apply C.lifts_unique (hD h)
    rw [e]; exact C.lifts_gen i
  · intro h x
    have e := hD h (C.add 0 x)
    have ea : C.drop (C.add 0 x) = x := by
      apply Subtype.ext
      funext j
      change put 0 x.val (j+1) = x.val j
      simp [put]
    rw [ea] at e
    apply Subtype.ext
    funext j
    cases j with
    | zero => exact e.1
    | succ j =>
      change _ = put 0 (h.val x).val (j+1)
      simp [put]
      exact congrArg (fun z : Subtype P => z.val j) e.2

private theorem transport (h : Equiv.Perm (Subtype P)) (hh : h ∈ C.groupOf) :
    ∃ p : Equiv.Perm ℕ, ∀ x j, (h x).val (p j) = blank ↔ x.val j = blank := by
  unfold groupOf at hh
  induction hh using Subgroup.closure_induction with
  | one => exact ⟨1,fun _ _ => Iff.rfl⟩
  | mem _ he =>
    obtain ⟨i,rfl⟩ := he
    exact ⟨_,fun x j => seq_blank i j x.val⟩
  | mul a b _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    exact ⟨p*q,fun x j => (hp (b x) (q j)).trans (hq x j)⟩
  | inv a _ ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p⁻¹,fun x j => ?_⟩
    have e := hp (a.symm x) (p.symm j)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at e
    exact e.symm

theorem build {n m : ℕ} (hsm : Finite (strand C.crossing n))
    (hl : Infinite (strand C.crossing (m+1))) : Nonempty (Deletion n m) := by
  refine ⟨{
    Ω := Subtype P
    s := C.crossing
    ins := C.add
    inj := fun j x y e => Subtype.ext (put_inj j (congrArg Subtype.val e))
    exchange := fun a b h => funext fun x => Subtype.ext (put_swap h x.val)
    allBraid := fun k => ⟨fun i _ => Equiv.ext fun x => Subtype.ext (seq_braid i x.val),
      fun i j e _ => Equiv.ext fun x => Subtype.ext (seq_far e x.val)⟩
    fixed := ?_
    delete := C.delete
    detect := ?_
    shift := C.shift
    small := hsm
    large := hl }⟩
  · intro x
    apply Subtype.ext
    change fwd 0 (put 0 (put 0 x.val)) = put 0 (put 0 x.val)
    rw [pass_eq,← put_swap (le_refl 0)]
  · let z : Subtype P := ⟨_,C.allMark⟩
    refine ⟨z,fun x j => x.val j = blank,fun x => rfl,?_,?_,C.transport⟩
    · intro i j
      change put i (fun _ => mark (1 : G)) j = blank ↔ j = i
      simp only [put]
      split_ifs <;> simp <;> omega
    · intro i l j
      change put i (put l (fun _ => mark (1 : G))) j = blank ↔ _
      simp only [put]
      split_ifs <;> simp <;> omega

end Streams.Closed
namespace Streams

open Y

variable {m : ℕ} {G : Type} [Group G] {s : ℕ → MulAut (W m)} (q : W m →* G)

def valAt (a : MulAut (W m)) (k : ℕ) : G :=
  if h : k < m then q (a (FreeGroup.of ⟨k,h⟩)) else 1

def Reads (a : MulAut (W m)) (k : ℕ) (u : Y G) (r : ℕ) : Prop :=
  match u with
  | actor g => k < m ∧ g = valAt q a k ∧ r = k+1
  | _ => r = k

def Good (s : ℕ → MulAut (W m)) (x : SeqY G) : Prop :=
  ∃ a ∈ strand s m, ∃ p : ℕ → ℕ, ∀ i, Reads q a (p i) (x i) (p (i+1))

private theorem read_le {a : MulAut (W m)} {k r : ℕ} {u : Y G}
    (h : Reads q a k u r) : k ≤ r ∧ r ≤ k+1 := by
  cases u <;> simp only [Reads] at h <;> omega

private theorem read_agree {a b : MulAut (W m)} {k r : ℕ} {u : Y G}
    (h : Reads q a k u r) (e : k < r → valAt q b k = valAt q a k) :
    Reads q b k u r := by
  cases u with
  | blank => exact h
  | mark => exact h
  | actor g =>
    obtain ⟨hk,hg,hr⟩ := h
    exact ⟨hk,hg.trans (e (by omega)).symm,hr⟩

def stepPair (d : Bool) (x y : Y G) : Y G × Y G :=
  if d then (move (deg x) y,x) else (y,move (deg y)⁻¹ x)

private theorem transform (hs : Artin s) {k : ℕ} (hk : k+1 < m)
    {a : MulAut (W m)} (ha : a ∈ strand s m) (d : Bool) :
    ∃ b ∈ strand s m, (∀ j, j < k ∨ k+1 < j → valAt q b j = valAt q a j) ∧
      stepPair d (actor (valAt q a k)) (actor (valAt q a (k+1))) =
        (actor (valAt q b k),actor (valAt q b (k+1))) := by
  have hl : k < m := by omega
  let u : Fin m := ⟨k,hl⟩
  let v : Fin m := ⟨k+1,hk⟩
  obtain ⟨hu,hv,hw⟩ := hs u v rfl
  change s k _ = _ at hu hv
  have hm : s k ∈ strand s m := Subgroup.subset_closure ⟨k,hk,rfl⟩
  have rest (j : ℕ) (hj : j < m) (e : j < k ∨ k+1 < j) :
      s k (FreeGroup.of ⟨j,hj⟩) = FreeGroup.of ⟨j,hj⟩ :=
    hw _ (by intro h; have := congrArg Fin.val h; simp [u] at this; omega)
      (by intro h; have := congrArg Fin.val h; simp [v] at this; omega)
  cases d with
  | true =>
    refine ⟨a*s k,(strand s m).mul_mem ha hm,?_,?_⟩
    · intro j hj
      unfold valAt
      split
      · rename_i hjm
        rw [MulAut.mul_apply,rest j hjm hj]
      · rfl
    · simp only [valAt,dif_pos hk,dif_pos hl,MulAut.mul_apply]
      change stepPair true (actor (q (a (FreeGroup.of u)))) (actor (q (a (FreeGroup.of v)))) =
        (actor (q (a (s k (FreeGroup.of u)))),actor (q (a (s k (FreeGroup.of v)))))
      simp [hu,hv,stepPair,move,deg]
  | false =>
    refine ⟨a*(s k)⁻¹,(strand s m).mul_mem ha ((strand s m).inv_mem hm),?_,?_⟩
    · intro j hj
      unfold valAt
      split
      · rename_i hjm
        rw [MulAut.mul_apply]
        have h := congrArg (fun z => (s k)⁻¹ z) (rest j hjm hj)
        rw [MulAut.inv_apply_self] at h
        rw [← h]
      · rfl
    · have e : (s k)⁻¹ (FreeGroup.of u) = FreeGroup.of v := by
        rw [← hv,MulAut.inv_apply_self]
      have f : (s k)⁻¹ (FreeGroup.of v) =
          (FreeGroup.of v)⁻¹ * FreeGroup.of u * FreeGroup.of v := by
        apply (s k).injective
        rw [MulAut.apply_inv_self,map_mul,map_mul,map_inv,hv,hu]
        group
      simp only [valAt,dif_pos hk,dif_pos hl,MulAut.mul_apply]
      change stepPair false (actor (q (a (FreeGroup.of u)))) (actor (q (a (FreeGroup.of v)))) =
        (actor (q (a ((s k)⁻¹ (FreeGroup.of u)))),actor (q (a ((s k)⁻¹ (FreeGroup.of v)))))
      simp [e,f,stepPair,move,deg]

private theorem read_pair (hs : Artin s) {a : MulAut (W m)} (ha : a ∈ strand s m)
    {k l r : ℕ} {u v : Y G} (hu : Reads q a k u l) (hv : Reads q a l v r) (d : Bool) :
    ∃ b ∈ strand s m, ∃ t : ℕ,
      (∀ j, j < k ∨ r ≤ j → valAt q b j = valAt q a j) ∧
      Reads q b k (stepPair d u v).1 t ∧ Reads q b t (stepPair d u v).2 r := by
  cases u <;> cases v
  all_goals try
    solve
    | refine ⟨a,ha,k,fun _ _ => rfl,?_⟩
      cases d <;> simp [Reads,stepPair,deg,move] at hu hv ⊢ <;> grind
    | refine ⟨a,ha,k+1,fun _ _ => rfl,?_⟩
      cases d <;> simp [Reads,stepPair,deg,move] at hu hv ⊢ <;> grind
  rename_i g h
  obtain ⟨hk,hg,rfl⟩ := hu
  obtain ⟨hl,hh,rfl⟩ := hv
  subst g; subst h
  obtain ⟨b,hb,e,h⟩ := transform q hs hl ha d
  refine ⟨b,hb,k+1,fun j hj => e j (by omega),?_⟩
  rw [h]
  exact ⟨⟨hk,rfl,rfl⟩,⟨hl,rfl,rfl⟩⟩

private theorem good_step (hs : Artin s) (i : ℕ) (x : SeqY G) (hx : Good q s x)
    (d : Bool) (y : SeqY G) (hpair : (y i,y (i+1)) = stepPair d (x i) (x (i+1)))
    (he : ∀ j, j ≠ i → j ≠ i+1 → y j = x j) : Good q s y := by
  obtain ⟨a,ha,p,hp⟩ := hx
  have hm : Monotone p := monotone_nat_of_le_succ fun j => (read_le q (hp j)).1
  obtain ⟨b,hb,t,hrest,hu,hv⟩ := read_pair q hs ha (hp i) (hp (i+1)) d
  rw [← hpair] at hu hv
  refine ⟨b,hb,(fun j => if j = i+1 then t else p j),fun j => ?_⟩
  by_cases e : j = i
  · subst j; simpa using hu
  by_cases f : j = i+1
  · subst j; simpa using hv
  simp only [if_neg f,if_neg (show j+1 ≠ i+1 by omega),he j e f]
  apply read_agree q (hp j)
  intro h
  apply hrest
  by_cases r : j < i
  · exact Or.inl (lt_of_lt_of_le h (hm (by omega)))
  exact Or.inr (hm (by omega))

theorem good_closed (hs : Artin s) : Closed (Good q s) where
  forward i x hx := good_step q hs i x hx true _ (by simp [fwd,stepPair])
    (by intro j e h; simp [fwd,e,h])
  backward i x hx := good_step q hs i x hx false _ (by simp [bwd,stepPair])
    (by intro j e h; simp [bwd,e,h])
  tail := by
    rintro x ⟨a,ha,p,hp⟩
    exact ⟨a,ha,fun j => p (j+1),fun i => hp (i+1)⟩
  insert := by
    rintro i x ⟨a,ha,p,hp⟩
    refine ⟨a,ha,(fun j => if j ≤ i then p j else p (j-1)),fun j => ?_⟩
    by_cases h : j < i
    · simpa [put,h,show j ≤ i by omega,show j+1 ≤ i by omega] using hp j
    by_cases e : j = i
    · subst j; simp [put,Reads]
    simp [put,h,e,show ¬ j ≤ i by omega,show ¬ j+1 ≤ i by omega]
    have h' := hp (j-1)
    rw [show j-1+1 = j by omega] at h'
    exact h'
  allMark := ⟨1,one_mem _,fun _ => 0,fun _ => rfl⟩

end Streams
namespace Streams

open Y

variable {m n Q : ℕ} {G : Type} [Group G] {s : ℕ → MulAut (W m)} {q : W m →* G}

private theorem at_start (hn : n < m) (hQ : Small s q Q) (x : Subtype (Good q s)) :
    ∃ J : Subgroup G, Finite J ∧ Nat.card J ≤ Q ∧ ∀ i < n, deg (x.val i) ∈ J := by
  obtain ⟨a,ha,p,hp⟩ := x.property
  have hm : Monotone p := monotone_nat_of_le_succ fun i => (read_le q (hp i)).1
  have hu (i : ℕ) : p i ≤ p 0 + i := by
    induction i with
    | zero => simp
    | succ i ih => have h := (read_le q (hp i)).2; omega
  let j : Fin m := if p 0 = 0 then ⟨n,hn⟩ else ⟨0,by omega⟩
  obtain ⟨hJ,hc⟩ := hQ a ha j
  refine ⟨_,hJ,hc,fun i hi => ?_⟩
  have h := hp i
  cases he : x.val i with
  | blank => exact one_mem _
  | mark => exact one_mem _
  | actor g =>
    rw [he] at h
    obtain ⟨hk,hg,_⟩ := h
    change g ∈ _
    rw [hg,valAt,dif_pos hk]
    apply Subgroup.subset_closure
    refine ⟨⟨p i,hk⟩,?_,rfl⟩
    intro e
    have h' := congrArg Fin.val e
    have h0 := hm (Nat.zero_le i)
    have h1 := hu i
    unfold j at h'
    split at h' <;> simp at h' <;> omega

private def reachable (J : Subgroup G) (x : SeqY G) (n : ℕ) (u : Y G) : Prop :=
  ∃ i : Fin n, ∃ a : J, u = move a.val (x i.val)

private theorem reachable_move {J : Subgroup G} {x : SeqY G} {u : Y G} {g : G}
    (h : reachable J x n u) (hg : g ∈ J) : reachable J x n (move g u) := by
  obtain ⟨i,a,rfl⟩ := h
  exact ⟨i,⟨_,J.mul_mem hg a.property⟩,move_move _ _ _⟩

private theorem orbit_bound {P : SeqY G → Prop} (C : Closed P) (J : Subgroup G) (x : Subtype P)
    (hx : ∀ i < n, deg (x.val i) ∈ J)
    (g : Equiv.Perm (Subtype P)) (hg : g ∈ strand C.crossing n) :
    (∀ j < n, reachable J x.val n ((g x).val j)) ∧ (∀ j, n ≤ j → (g x).val j = x.val j) := by
  have hd {u : Y G} (h : reachable J x.val n u) : deg u ∈ J := by
    obtain ⟨i,a,rfl⟩ := h
    rw [deg_move]
    exact J.mul_mem (J.mul_mem a.property (hx _ i.isLt)) (J.inv_mem a.property)
  unfold strand at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨fun j hj => ⟨⟨j,hj⟩,1,(move_one _).symm⟩,fun _ _ => rfl⟩
  | mul_left a ha b hb ih =>
    obtain ⟨i,hi,rfl⟩ := ha
    have u := ih.1 i (by omega)
    have v := ih.1 (i+1) hi
    constructor
    · intro j hj
      change reachable _ _ _ (fwd i (b x).val j)
      unfold fwd
      split_ifs
      · exact reachable_move v (hd u)
      · exact u
      · exact ih.1 j hj
    · intro j hj
      change fwd i (b x).val j = _
      rw [fwd,if_neg (show j ≠ i by omega),if_neg (show j ≠ i+1 by omega),ih.2 j hj]
  | inv_mul_cancel a ha b hb ih =>
    obtain ⟨i,hi,rfl⟩ := ha
    have u := ih.1 i (by omega)
    have v := ih.1 (i+1) hi
    constructor
    · intro j hj
      change reachable _ _ _ (bwd i (b x).val j)
      unfold bwd
      split_ifs
      · exact v
      · exact reachable_move u (J.inv_mem (hd v))
      · exact ih.1 j hj
    · intro j hj
      change bwd i (b x).val j = _
      rw [bwd,if_neg (show j ≠ i by omega),if_neg (show j ≠ i+1 by omega),ih.2 j hj]

theorem small (hn : n < m) (hQ : Small s q Q) (C : Closed (Good q s)) :
    Finite (strand C.crossing n) := by
  choose J hJ hcard hdeg using at_start hn hQ
  have emb (x : Subtype (Good q s)) : Nonempty (J x ↪ Fin Q) := by
    have hf := hJ x
    letI := Fintype.ofFinite (J x)
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact hcard x
  let e (x) := (emb x).some
  let code (x y : Subtype (Good q s)) (j i : Fin n) (k : Fin Q) :=
    ∃ a : J x, e x a = k ∧ y.val j.val = move a.val (x.val i.val)
  apply finite_action C.crossing n code
  intro x g h eq
  have r := orbit_bound C (J x) x (hdeg x) g.val g.property
  have t := orbit_bound C (J x) x (hdeg x) h.val h.property
  apply Subtype.ext
  funext j
  by_cases hj : j < n
  · obtain ⟨i,a,ha⟩ := r.1 j hj
    have hv : code x (g.val x) ⟨j,hj⟩ i (e x a) := ⟨a,rfl,ha⟩
    rw [eq] at hv
    obtain ⟨b,hb,he⟩ := hv
    have hba := (e x).injective hb
    subst b
    exact ha.trans he.symm
  exact (r.2 j (by omega)).trans (t.2 j (by omega)).symm

end Streams
namespace Streams

open Y

variable {m : ℕ} {G : Type} [Group G] {s : ℕ → MulAut (W m)} {q : W m →* G}

private def setup (q : W m →* G) (i : ℕ) (g : G) (j : ℕ) : Y G :=
  if j < i then actor (valAt q 1 j) else if j = i then mark g
  else if j ≤ m then actor (valAt q 1 (j-1)) else blank

private def state (q : W m →* G) (s : ℕ → MulAut (W m)) (i : ℕ) (hi : i ≤ m)
    (g : G) : Subtype (Good q s) := by
  refine ⟨setup q i g,1,one_mem _,fun j => if j ≤ i then j else if j ≤ m then j-1 else m,
    fun j => ?_⟩
  simp only [setup]
  split_ifs <;> simp [Reads] <;> omega

variable (C : Closed (Good q s))

private def link (x y : Subtype (Good q s)) : Prop :=
  ∃ h : strand C.crossing (m+1), h.val x = y

private theorem symm_link {x y} (h : link C x y) : link C y x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a⁻¹,a.val.symm_apply_apply _⟩

private theorem trans_link {x y z} (h : link C x y) (e : link C y z) : link C x z := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := e
  exact ⟨b*a,rfl⟩

private theorem right_link (i : ℕ) (hi : i < m) (g : G) :
    link C (state q s i (by omega) g) (state q s (i+1) hi g) := by
  refine ⟨⟨C.crossing i,Subgroup.subset_closure ⟨i,by omega,rfl⟩⟩,?_⟩
  apply Subtype.ext
  funext j
  change fwd i (setup q i g) j = setup q (i+1) g j
  by_cases e : j = i
  · subst j; simp [fwd,setup,show i+1 ≤ m from hi,move,deg]
  by_cases f : j = i+1
  · subst j; simp [fwd,setup]
  simp only [fwd,if_neg e,if_neg f,setup]
  split_ifs <;> first | rfl | omega

private theorem left_link (i : ℕ) (hi : i < m) (g : G) :
    link C (state q s (i+1) hi g) (state q s i (by omega) (valAt q 1 i * g)) := by
  refine ⟨⟨C.crossing i,Subgroup.subset_closure ⟨i,by omega,rfl⟩⟩,?_⟩
  apply Subtype.ext
  funext j
  change fwd i (setup q (i+1) g) j = setup q i (valAt q 1 i * g) j
  by_cases e : j = i
  · subst j; simp [fwd,setup,move,deg]
  by_cases f : j = i+1
  · subst j; simp [fwd,setup,show i+1 ≤ m from hi]
  simp only [fwd,if_neg e,if_neg f,setup]
  split_ifs <;> first | rfl | omega

private theorem from_zero (i : ℕ) (hi : i ≤ m) (g : G) :
    link C (state q s 0 (Nat.zero_le _) g) (state q s i hi g) := by
  induction i with
  | zero => exact ⟨1,rfl⟩
  | succ i ih => exact trans_link C (ih (by omega)) (right_link C i hi g)

private theorem run_word (w : W m) (g : G) :
    link C (state q s 0 (Nat.zero_le _) g) (state q s 0 (Nat.zero_le _) (q w * g)) := by
  induction w using FreeGroup.induction_on generalizing g with
  | C1 =>
    rw [map_one,one_mul]
    exact ⟨1,rfl⟩
  | of i =>
    have e : q (FreeGroup.of i) = valAt q 1 i.val := by
      rw [valAt,dif_pos i.isLt]; rfl
    rw [e]
    exact trans_link C (from_zero C (i.val+1) i.isLt g)
      (trans_link C (left_link C i.val i.isLt g)
        (symm_link C (from_zero C i.val (by omega) _)))
  | inv_of i ih =>
    rw [map_inv]
    have h := ih ((q (FreeGroup.of i))⁻¹ * g)
    rw [mul_inv_cancel_left] at h
    exact symm_link C h
  | mul a b ih jh =>
    rw [map_mul,mul_assoc]
    exact trans_link C (jh g) (ih _)

theorem large [Infinite G] (hq : Function.Surjective q) :
    Infinite (strand C.crossing (m+1)) := by
  have h (g : G) : link C (state q s 0 (Nat.zero_le _) 1) (state q s 0 (Nat.zero_le _) g) := by
    obtain ⟨w,rfl⟩ := hq g
    simpa only [mul_one] using run_word C w 1
  unfold link at h
  choose f hf using h
  apply Infinite.of_injective f
  intro g b e
  have h' := hf g
  rw [e,hf] at h'
  have a : mark b = mark g := congrArg (fun z => z.val 0) h'
  cases a; rfl

end Streams

theorem streams {n m : ℕ} (hn : n < m) {s : ℕ → MulAut (W m)} (hs : Artin s)
    {G : Type} [Group G] [Infinite G] {q : W m →* G} (hq : Function.Surjective q)
    {Q : ℕ} (hQ : Small s q Q) : Nonempty (Deletion n m) := by
  let C := Streams.good_closed q hs
  exact C.build (Streams.small hn hQ C) (Streams.large C hq)

structure LocalModel (n m : ℕ) where
  H : Type
  [grp : Group H]
  s : ℕ → H
  D : H →* H
  shift : ∀ i, D (s i) = s (i+1)
  far : ∀ h, Commute (s 0) (D (D h))
  braid : s 0 * s 1 * s 0 = s 1 * s 0 * s 1
  X : Type
  e : X
  j : X → H
  code : Function.Injective (fun p : X × X => D (j p.2) * j p.1)
  head : ∀ a b : X, ∀ g h : H, D g * j a = D h * j b → a = b ∧ g = h
  R : Equiv.Perm (X × X)
  rule : ∀ p, D (j (R p).2) * j (R p).1 = s 0 * (D (j p.2) * j p.1)
  small : Finite (strand s n)
  large : Infinite (strand s (m+1))

namespace Deletion

variable {n m : ℕ} (A : Deletion n m)

abbrev arena := Subgroup.closure (Set.range A.s)

def gate (i : ℕ) : A.arena := ⟨A.s i, Subgroup.subset_closure ⟨i,rfl⟩⟩

private theorem gate_eq (k : ℕ) :
    (strand A.gate k).map A.arena.subtype = strand A.s k := by
  unfold strand
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨A.gate i,⟨i,hi,rfl⟩,rfl⟩

private def gateEquiv (k : ℕ) : strand A.gate k ≃ strand A.s k := by
  rw [← A.gate_eq k]
  exact ((strand A.gate k).equivMapOfInjective A.arena.subtype
    (fun _ _ h => Subtype.ext h)).toEquiv

private theorem far_gate (D : A.arena →* A.arena)
    (hD : ∀ i, D (A.gate i) = A.gate (i+1)) (h : A.arena) :
    Commute (A.gate 0) (D (D h)) := by
  obtain ⟨g,hg⟩ := h
  unfold arena at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    change Commute (A.gate 0) (D (D (A.gate i)))
    rw [hD,hD]
    apply Subtype.ext
    exact (A.allBraid (i+4)).2 0 (i+2) (by omega) (by omega)
  | one =>
    change Commute (A.gate 0) (D (D 1))
    rw [map_one,map_one]
    exact Commute.one_right _
  | mul x y hx hy ix iy =>
    change Commute (A.gate 0) (D (D ((⟨x,hx⟩ : A.arena) * ⟨y,hy⟩)))
    rw [map_mul,map_mul]
    exact ix.mul_right iy
  | inv x hx ix =>
    change Commute (A.gate 0) (D (D (⟨x,hx⟩ : A.arena)⁻¹))
    rw [map_inv,map_inv]
    exact ix.inv_right

def single := {x : A.arena // ∃ i, ∀ u, x.val (A.ins i u) = A.ins 0 u}

def pairCode (D : A.arena →* A.arena) (p : A.single × A.single) : A.arena :=
  D p.2.val * p.1.val

def doubleBlank (h : A.arena) : Prop :=
  ∃ i j, ∀ u, h.val (A.ins i (A.ins j u)) = A.ins 0 (A.ins 0 u)

private theorem find_slot (h : A.arena) (i : ℕ) (g : A.arena)
    (hi : ∀ u, h.val (A.ins i u) = A.ins 0 (g.val u)) :
    (∀ j, ∀ b : A.arena, (∀ u, h.val (A.ins j u) = A.ins 0 (b.val u)) → i = j) ∧
    (∀ j l, (∀ u, h.val (A.ins j (A.ins l u)) = A.ins 0 (A.ins 0 u)) →
      ∃ k, ∀ u, h.val (A.ins i (A.ins k u)) = A.ins 0 (A.ins 0 u)) := by
  obtain ⟨z,B,h0,h1,h2,hb⟩ := A.detect
  obtain ⟨p,hp⟩ := hb h.val h.property
  have pick (a : ℕ) (v : A.arena) (he : ∀ u, h.val (A.ins a u) = A.ins 0 (v.val u)) :
      p.symm 0 = a := by
    apply (h1 a _).mp
    apply (hp _ _).mp
    rw [p.apply_symm_apply, he]
    exact h0 _
  have hpi := pick i g hi
  refine ⟨fun j b hj => hpi.symm.trans (pick j b hj),?_⟩
  intro j l hbl
  have hbi : B (A.ins j (A.ins l z)) (p.symm 0) := by
    apply (hp _ _).mp
    rw [p.apply_symm_apply,hbl]
    exact h0 _
  rw [hpi,h2] at hbi
  clear hpi
  rcases hbi with rfl | hbi
  · exact ⟨l,hbl⟩
  split at hbi
  · rename_i hlt
    subst i
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
    refine ⟨k, fun u => ?_⟩
    have e : A.ins l (A.ins k u) = A.ins (k+1) (A.ins l u) :=
      congrFun (A.exchange l k (by omega)) u
    rw [e,hbl]
  · rename_i hge
    subst i
    refine ⟨j, fun u => ?_⟩
    have e : A.ins j (A.ins l u) = A.ins (l+1) (A.ins j u) :=
      congrFun (A.exchange j l (by omega)) u
    rw [← e,hbl]

variable {A} (D : A.arena →* A.arena)
  (hd : ∀ (h : A.arena) x, (D h).val (A.ins 0 x) = A.ins 0 (h.val x))

include hd in
private theorem factor_single (a b : A.single) (g h : A.arena)
    (he : D g * a.val = D h * b.val) : a = b ∧ g = h := by
  obtain ⟨i,hi⟩ := a.property
  obtain ⟨j,hj⟩ := b.property
  have x (u) : (D g * a.val).val (A.ins i u) = A.ins 0 (g.val u) := by
    change (D g).val (a.val.val (A.ins i u)) = _
    rw [hi, hd]
  have y (u) : (D g * a.val).val (A.ins j u) = A.ins 0 (h.val u) := by
    rw [he]
    change (D h).val (b.val.val (A.ins j u)) = _
    rw [hj,hd]
  have e := (find_slot A _ i g x).1 j h y
  subst j
  have egh : g = h :=
    Subtype.ext (Equiv.ext (fun u => A.inj 0 ((x u).symm.trans (y u))))
  subst h
  exact ⟨Subtype.ext (mul_left_cancel he),rfl⟩

include hd in
private theorem pair_inj : Function.Injective (A.pairCode D) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  obtain ⟨h,k⟩ := factor_single D hd a c b.val d.val he
  exact Prod.ext h (Subtype.ext k)

include hd in
private theorem two_factor (h : A.arena) :
    A.doubleBlank h ↔ ∃ p, A.pairCode D p = h := by
  constructor
  · rintro ⟨j,l,hbl⟩
    obtain ⟨i,b,hb,he⟩ := A.delete h.val h.property 0
    let g : A.arena := ⟨b,hb⟩
    have hi (u) : h.val (A.ins i u) = A.ins 0 (g.val u) := congrFun he u
    obtain ⟨k,hk⟩ := (find_slot A h i g hi).2 j l hbl
    have hg : ∀ u, g.val (A.ins k u) = A.ins 0 u := by
      intro u
      apply A.inj 0
      rw [← hi,hk]
    have hx : ∀ u, ((D g)⁻¹ * h).val (A.ins i u) = A.ins 0 u := by
      intro u
      change (D g).val.symm (h.val (A.ins i u)) = _
      rw [hi, ← hd, Equiv.symm_apply_apply]
    refine ⟨(⟨_,i,hx⟩,⟨g,k,hg⟩),?_⟩
    exact mul_inv_cancel_left (D g) h
  · rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨i,hi⟩ := a.property
    obtain ⟨j,hj⟩ := b.property
    refine ⟨i,j,fun u => ?_⟩
    change (D b.val).val (a.val.val (A.ins i (A.ins j u))) = _
    rw [hi,hd,hj]

include hd in
private theorem local_perm : ∃ R : Equiv.Perm (A.single × A.single),
    ∀ p, A.pairCode D (R p) = A.gate 0 * A.pairCode D p := by
  have stable (g : A.arena) (hg : ∀ u, g.val (A.ins 0 (A.ins 0 u)) = A.ins 0 (A.ins 0 u))
      (p : A.single × A.single) : ∃ q, A.pairCode D q = g * A.pairCode D p := by
    obtain ⟨i,j,h⟩ := (two_factor D hd _).mpr ⟨p,rfl⟩
    apply (two_factor D hd _).mp
    refine ⟨i,j,fun u => ?_⟩
    change g.val ((A.pairCode D p).val (A.ins i (A.ins j u))) = _
    rw [h,hg]
  choose r hr using stable (A.gate 0) A.fixed
  have hi (u : A.Ω) : ((A.gate 0)⁻¹).val (A.ins 0 (A.ins 0 u)) = A.ins 0 (A.ins 0 u) := by
    change (A.s 0).symm (A.ins 0 (A.ins 0 u)) = _
    exact (congrArg (A.s 0).symm (A.fixed u)).symm.trans (Equiv.symm_apply_apply _ _)
  choose t ht using stable (A.gate 0)⁻¹ hi
  have hrt (p) : r (t p) = p := by
    apply pair_inj D hd
    rw [hr,ht,mul_inv_cancel_left]
  have htr (p) : t (r p) = p := by
    apply pair_inj D hd
    rw [ht,hr,inv_mul_cancel_left]
  exact ⟨⟨r,t,htr,hrt⟩,hr⟩

end Deletion

theorem localize {n m : ℕ} (A : Deletion n m) : Nonempty (LocalModel n m) := by
  obtain ⟨D,hd,h0⟩ := A.shift
  have hd' (i : ℕ) : D (A.gate i) = A.gate (i+1) := Subtype.ext (hd i _ rfl)
  obtain ⟨r,hr⟩ := Deletion.local_perm D h0
  have hf := A.small
  exact ⟨{
    H := A.arena
    s := A.gate
    D := D
    shift := hd'
    far := A.far_gate D hd'
    braid := Subtype.ext ((A.allBraid 3).1 0 (by omega))
    X := A.single
    e := ⟨1,0,fun _ => rfl⟩
    j := Subtype.val
    code := Deletion.pair_inj D h0
    head := Deletion.factor_single D h0
    R := r
    rule := hr
    small := Finite.of_equiv _ (A.gateEquiv n).symm
    large := (A.gateEquiv (m+1)).infinite_iff.mpr A.large }⟩

abbrev Vec (X : Type) := X →₀ ℂ

namespace LocalModel

variable {n m : ℕ} (A : LocalModel n m)

instance modelGroup : Group A.H := A.grp

private def letter : Module.Basis A.X ℂ (Vec A.X) := Finsupp.basisSingleOne

private def exchange : Equiv.Perm (A.X × A.X) :=
  (Equiv.prodComm _ _).trans (A.R.trans (Equiv.prodComm _ _))

private def crossing : (Vec A.X ⊗[ℂ] Vec A.X) ≃ₗ[ℂ] (Vec A.X ⊗[ℂ] Vec A.X) :=
  (A.letter.tensorProduct A.letter).equiv (A.letter.tensorProduct A.letter) A.exchange

private theorem crossing_tmul (a b : A.X) :
    A.crossing (A.letter a ⊗ₜ[ℂ] A.letter b) =
    A.letter (A.exchange (a,b)).1 ⊗ₜ[ℂ] A.letter (A.exchange (a,b)).2 := by
  have h := Module.Basis.equiv_apply (A.letter.tensorProduct A.letter)
    (a,b) (A.letter.tensorProduct A.letter) A.exchange
  rw [Module.Basis.tensorProduct_apply,Module.Basis.tensorProduct_apply'] at h
  exact h

private theorem exchange_rule (g : A.H) (a b : A.X) :
    A.D (A.D g * A.j (A.exchange (a,b)).1) * A.j (A.exchange (a,b)).2 =
    A.s 0 * (A.D (A.D g * A.j a) * A.j b) := by
  have h : A.D (A.j (A.exchange (a,b)).1) * A.j (A.exchange (a,b)).2 =
      A.s 0 * (A.D (A.j a) * A.j b) := A.rule (b,a)
  rw [map_mul,map_mul,mul_assoc,h,mul_assoc,← mul_assoc (A.D (A.D g)) (A.s 0),
    ← (A.far g).eq]
  simp only [mul_assoc]

private def triple (p : (A.X × A.X) × A.X) : A.H :=
  A.D (A.D (A.j p.1.1) * A.j p.1.2) * A.j p.2

private def left3 (p : (A.X × A.X) × A.X) := (A.exchange p.1,p.2)
private def right3 (p : (A.X × A.X) × A.X) :=
  ((p.1.1,(A.exchange (p.1.2,p.2)).1),(A.exchange (p.1.2,p.2)).2)

private theorem set_braid (p : (A.X × A.X) × A.X) :
    A.right3 (A.left3 (A.right3 p)) = A.left3 (A.right3 (A.left3 p)) := by
  have inj : Function.Injective A.triple := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ h
    obtain ⟨hc,hb⟩ := A.head c f (A.D (A.j a) * A.j b) (A.D (A.j d) * A.j e) h
    have hj : (b,a) = (e,d) := A.code hb
    have h' : b = e := congrArg Prod.fst hj
    have h'' : a = d := congrArg Prod.snd hj
    subst b; subst a; subst c; rfl
  have hl (q) : A.triple (A.left3 q) = A.s 1 * A.triple q := by
    obtain ⟨⟨a,b⟩,c⟩ := q
    change A.D (A.D (A.j (A.exchange (a,b)).1) * A.j (A.exchange (a,b)).2) * A.j c =
      A.s 1 * (A.D (A.D (A.j a) * A.j b) * A.j c)
    have e : A.D (A.j (A.exchange (a,b)).1) * A.j (A.exchange (a,b)).2 =
        A.s 0 * (A.D (A.j a) * A.j b) := A.rule (b,a)
    rw [e,map_mul,A.shift,mul_assoc]
  have hr (q) : A.triple (A.right3 q) = A.s 0 * A.triple q :=
    A.exchange_rule (A.j q.1.1) q.1.2 q.2
  apply inj
  rw [hr,hl,hr,hl,hr,hl]
  simp only [← mul_assoc,A.braid]

private theorem lin_braid : IsYBE (Vec A.X) A.crossing := by
  let B := (A.letter.tensorProduct A.letter).tensorProduct A.letter
  let U := LinearEquiv.rTensor (Vec A.X) A.crossing
  let V := (TensorProduct.assoc ℂ (Vec A.X) (Vec A.X) (Vec A.X)).trans
    ((LinearEquiv.lTensor (Vec A.X) A.crossing).trans
      (TensorProduct.assoc ℂ (Vec A.X) (Vec A.X) (Vec A.X)).symm)
  have hu (p) : U (B p) = B (A.left3 p) := by
    obtain ⟨⟨a,b⟩,c⟩ := p
    simp only [U, B, left3, Module.Basis.tensorProduct_apply', LinearEquiv.rTensor_tmul,
      crossing_tmul]
  have hv (p) : V (B p) = B (A.right3 p) := by
    obtain ⟨⟨a,b⟩,c⟩ := p
    simp only [V, B, right3, Module.Basis.tensorProduct_apply', LinearEquiv.trans_apply,
      TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul, crossing_tmul,
      TensorProduct.assoc_symm_tmul]
  change V.trans (U.trans V) = U.trans (V.trans U)
  apply B.ext'
  intro p
  simp only [LinearEquiv.trans_apply,hu,hv,A.set_braid]

private def rows : ℕ → Type
  | 0 => Unit
  | k+1 => rows k × A.X

private def rowBasis : (k : ℕ) → Module.Basis (A.rows k) ℂ (T (Vec A.X) k)
  | 0 => Module.Basis.singleton Unit ℂ
  | k+1 => (rowBasis k).tensorProduct A.letter

private def label : (k : ℕ) → A.rows k → A.H
  | 0, _ => 1
  | k+1, q => A.D (label k q.1) * A.j q.2

private theorem label_inj (k : ℕ) : Function.Injective (A.label k) := by
  induction k with
  | zero =>
    intro a b _
    exact @Subsingleton.elim Unit _ a b
  | succ k ih =>
    intro a b h
    obtain ⟨h1,h2⟩ := A.head a.2 b.2 (A.label k a.1) (A.label k b.1) h
    exact Prod.ext (ih h2) h1

private def acts (k : ℕ) (g : A.H) (f : Module.End ℂ (T (Vec A.X) k)) : Prop :=
  ∀ x, ∃ y, f (A.rowBasis k x) = A.rowBasis k y ∧ A.label k y = g * A.label k x

private def both (k i : ℕ) (f : T (Vec A.X) k ≃ₗ[ℂ] T (Vec A.X) k) : Prop :=
  A.acts k (A.s i) f.toLinearMap ∧ A.acts k (A.s i)⁻¹ f.symm.toLinearMap

private theorem row_succ (k : ℕ) (x : A.rows k) (a : A.X) :
    A.rowBasis (k+1) (x,a) = A.rowBasis k x ⊗ₜ[ℂ] A.letter a :=
  Module.Basis.tensorProduct_apply _ _ _ _

private theorem both_last (k : ℕ) :
    A.both (k+2) 0 (lastR (Vec A.X) A.crossing k) := by
  let F := lastR (Vec A.X) A.crossing k
  have run (x : A.rows k) (a b : A.X) :
      F (A.rowBasis (k+2) ((x,a),b)) =
      A.rowBasis (k+2) ((x,(A.exchange (a,b)).1),(A.exchange (a,b)).2) := by
    let B := ((A.rowBasis k).tensorProduct A.letter).tensorProduct A.letter
    change lastR (Vec A.X) A.crossing k (B ((x,a),b)) =
      B ((x,(A.exchange (a,b)).1),(A.exchange (a,b)).2)
    simp only [B, lastR, Module.Basis.tensorProduct_apply', LinearEquiv.trans_apply,
      TensorProduct.assoc_tmul,
      LinearEquiv.lTensor_tmul, crossing_tmul, TensorProduct.assoc_symm_tmul]
  constructor
  · rintro ⟨⟨x,a⟩,b⟩
    exact ⟨_,run x a b,A.exchange_rule (A.label k x) a b⟩
  · rintro ⟨⟨x,a⟩,b⟩
    obtain ⟨⟨c,d⟩,he⟩ := A.exchange.surjective (a,b)
    refine ⟨((x,c),d), ?_, ?_⟩
    · have h := run x c d
      rw [he] at h
      exact (congrArg F.symm h).symm.trans (F.symm_apply_apply _)
    · have h := A.exchange_rule (A.label k x) c d
      rw [he] at h
      exact ((congrArg (fun z => (A.s 0)⁻¹ * z) h).trans
        (inv_mul_cancel_left _ _)).symm

private theorem acts_up {k : ℕ} {g : A.H} {f : T (Vec A.X) k ≃ₗ[ℂ] T (Vec A.X) k}
    (hf : A.acts k g f.toLinearMap) :
    A.acts (k+1) (A.D g) (LinearEquiv.rTensor (Vec A.X) f).toLinearMap := by
  rintro ⟨x,a⟩
  obtain ⟨y,hy,h⟩ := hf x
  refine ⟨(y,a),?_,?_⟩
  · change f.rTensor (Vec A.X) (A.rowBasis (k+1) (x,a)) = _
    change f (A.rowBasis k x) = _ at hy
    rw [row_succ,row_succ,LinearEquiv.rTensor_tmul,hy]
  · change A.D (A.label k y) * A.j a = A.D g * (A.D (A.label k x) * A.j a)
    rw [h,map_mul,mul_assoc]

private theorem both_up {k i : ℕ} {f : T (Vec A.X) k ≃ₗ[ℂ] T (Vec A.X) k}
    (hf : A.both k i f) :
    A.both (k+1) (i+1) (LinearEquiv.rTensor (Vec A.X) f) := by
  have h := A.acts_up (f := f) hf.1
  have e := A.acts_up (f := f.symm) hf.2
  rw [A.shift] at h
  rw [map_inv,A.shift] at e
  exact ⟨h,e⟩

private theorem match_gens (k : ℕ) :
    (∀ f ∈ gens (Vec A.X) A.crossing k, ∃ i, i+1 < k ∧ A.both k i f) ∧
    (∀ i, i+1 < k → ∃ f ∈ gens (Vec A.X) A.crossing k, A.both k i f) := by
  induction k with
  | zero => simp [gens]
  | succ k ih =>
    cases k with
    | zero => simp [gens]
    | succ k =>
      rw [gens]
      constructor
      · rintro f (rfl | ⟨b,hb,rfl⟩)
        · exact ⟨0,by omega,A.both_last k⟩
        obtain ⟨i,hi,h⟩ := ih.1 b hb
        exact ⟨i+1,by omega,A.both_up h⟩
      · intro i hi
        cases i with
        | zero => exact ⟨_,Or.inl rfl,A.both_last k⟩
        | succ i =>
          obtain ⟨f,hf,h⟩ := ih.2 i (by omega)
          exact ⟨_,Or.inr ⟨f,hf,rfl⟩,A.both_up h⟩

end LocalModel
namespace LocalModel

variable {n m : ℕ} (A : LocalModel n m)

private theorem acts_mul {k : ℕ} {g h : A.H} {f f' : Module.End ℂ (T (Vec A.X) k)}
    (hf : A.acts k g f) (hh : A.acts k h f') : A.acts k (g*h) (f*f') := by
  intro x
  obtain ⟨y,hy,hxy⟩ := hh x
  obtain ⟨z,hz,hyz⟩ := hf y
  exact ⟨z, by rw [Module.End.mul_apply, hy,hz], by rw [hyz,hxy,mul_assoc]⟩

private theorem acts_one (k : ℕ) : A.acts k 1 1 :=
  fun x => ⟨x,rfl,(one_mul _).symm⟩

private def operators (k : ℕ) : Set (Module.End ℂ (T (Vec A.X) k)) :=
  (fun e => e.toLinearMap) '' gens (Vec A.X) A.crossing k ∪
  (fun e => e.symm.toLinearMap) '' gens (Vec A.X) A.crossing k

private theorem word_acts (k : ℕ) (f : Module.End ℂ (T (Vec A.X) k))
    (hf : f ∈ Submonoid.closure (A.operators k)) :
    ∃ g : strand A.s k, A.acts k g.val f := by
  induction hf using Submonoid.closure_induction with
  | one => exact ⟨1,A.acts_one k⟩
  | mem f hf =>
    rcases hf with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · obtain ⟨i,hi,h⟩ := (A.match_gens k).1 _ hx
      exact ⟨⟨A.s i, Subgroup.subset_closure ⟨i,hi,rfl⟩⟩,h.1⟩
    · obtain ⟨i,hi,h⟩ := (A.match_gens k).1 _ hx
      have hs : A.s i ∈ strand A.s k := Subgroup.subset_closure ⟨i,hi,rfl⟩
      exact ⟨⟨_, (strand A.s k).inv_mem hs⟩,h.2⟩
  | mul f g _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a*b,A.acts_mul ha hb⟩

private theorem finite_words : FiniteDimensional ℂ (img (Vec A.X) A.crossing n) := by
  let S := Submonoid.closure (A.operators n)
  have h (f : S) := A.word_acts n f.val f.property
  choose p hp using h
  have hi : Function.Injective p := by
    intro f g hfg
    apply Subtype.ext
    apply (A.rowBasis n).ext
    intro x
    obtain ⟨y,hy,hxy⟩ := hp f x
    obtain ⟨z,hz,hxz⟩ := hp g x
    have e : y = z := A.label_inj n (by rw [hxy,hxz,hfg])
    rw [hy,hz,e]
  have hs := A.small
  have fin : (S : Set (Module.End ℂ (T (Vec A.X) n))).Finite := Finite.of_injective p hi
  change FiniteDimensional ℂ (Algebra.adjoin ℂ (A.operators n)).toSubmodule
  rw [Algebra.adjoin_eq_span]
  exact FiniteDimensional.span_of_finite ℂ fin

private theorem realize {k : ℕ} {g : A.H} (hg : g ∈ strand A.s k) :
    ∃ f : img (Vec A.X) A.crossing k, A.acts k g f.val := by
  unfold strand at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨1,A.acts_one k⟩
  | mul_left x hx y _ ih =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨f,hf,h⟩ := (A.match_gens k).2 i hi
    obtain ⟨p,hp⟩ := ih
    have hmem : f.toLinearMap ∈ img (Vec A.X) A.crossing k :=
      Algebra.subset_adjoin (Or.inl ⟨f,hf,rfl⟩)
    exact ⟨⟨_,(img (Vec A.X) A.crossing k).mul_mem hmem p.property⟩,A.acts_mul h.1 hp⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨f,hf,h⟩ := (A.match_gens k).2 i hi
    obtain ⟨p,hp⟩ := ih
    have hmem : f.symm.toLinearMap ∈ img (Vec A.X) A.crossing k :=
      Algebra.subset_adjoin (Or.inr ⟨f,hf,rfl⟩)
    exact ⟨⟨_,(img (Vec A.X) A.crossing k).mul_mem hmem p.property⟩,A.acts_mul h.2 hp⟩

private def emptyRow : (k : ℕ) → A.rows k
  | 0 => ()
  | k+1 => (emptyRow k,A.e)

private theorem large_words :
    ¬ FiniteDimensional ℂ (Vec A.X) ∧
    ¬ FiniteDimensional ℂ (img (Vec A.X) A.crossing (m+1)) := by
  let k := m+1
  have hi := A.large
  have h (g : strand A.s k) := A.realize g.property
  choose F hF using h
  let x := A.emptyRow k
  choose y hy hcode using fun g => hF g x
  have inj : Function.Injective y := by
    intro g g' e
    apply Subtype.ext
    apply mul_right_cancel (b := A.label k x)
    rw [← hcode,← hcode,e]
  constructor
  · intro hfd
    have hf : Finite A.X := A.letter.linearIndependent.finite
    have hall (j : ℕ) : Finite (A.rows j) := by
      induction j with
      | zero => change Finite Unit; infer_instance
      | succ j ih => change Finite (A.rows j × A.X); infer_instance
    have hk := hall k
    exact hi.not_finite (Finite.of_injective y inj)
  · intro hfd
    let ev : img (Vec A.X) A.crossing k →ₗ[ℂ] T (Vec A.X) k :=
      { toFun := fun f => f.val (A.rowBasis k x)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have he : ev ∘ F = A.rowBasis k ∘ y := funext hy
    have hl : LinearIndependent ℂ F := LinearIndependent.of_comp ev
      (by rw [he]; exact (A.rowBasis k).linearIndependent.comp y inj)
    exact hi.not_finite hl.finite

end LocalModel

theorem linearize {n m : ℕ} (A : LocalModel n m) :
    ¬ FiniteDimensional ℂ (Vec A.X) ∧
    ∃ R : (Vec A.X ⊗[ℂ] Vec A.X) ≃ₗ[ℂ] (Vec A.X ⊗[ℂ] Vec A.X),
      IsYBE (Vec A.X) R ∧ FiniteDimensional ℂ (img (Vec A.X) R n) ∧
      ¬ FiniteDimensional ℂ (img (Vec A.X) R (m+1)) :=
  ⟨A.large_words.1,A.crossing,A.lin_braid,A.finite_words,A.large_words.2⟩

end
end Disproof

open Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279159.main) := by
  rintro ⟨n, h⟩
  obtain ⟨s, hs, hb⟩ := artin_exists (n+2)
  obtain ⟨G, inst, q, Q, infG, hq, hQ⟩ := group_model (by omega) hs hb
  obtain ⟨A⟩ := streams (n := n) (by omega) hs hq hQ
  obtain ⟨B⟩ := localize A
  obtain ⟨hi, R, hy, hf, hn⟩ := linearize B
  exact hn (h _ hi R hy hf _ (by omega))
