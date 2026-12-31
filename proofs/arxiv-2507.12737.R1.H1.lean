import OMAReductions.R_arxiv_2507_12737_R1
-- Credit: @Qwert-ly
import Mathlib

namespace GridProof
noncomputable section
open Classical Finset OMA.S_arxiv_2507_12737

private abbrev K := ZMod 2

private def bit {A : Type} (a b : A) : K := if a = b then 1 else 0

private lemma twice (x : K) : x + x = 0 := CharTwo.add_self_eq_zero x

private lemma cancel (a b c : K) : a + b + (b + c) = a + c := by
  rw [add_assoc, ← add_assoc b, twice, zero_add]

variable {V E : Type} [Fintype E] (s t : E → V)

private def bd (x : E → K) (v : V) : K :=
  ∑ e, x e * (bit v (s e) + bit v (t e))

private abbrev Cy := {x : E → K // ∀ v, bd s t x v = 0}

private lemma pairSum [Fintype V] (x : E → K) (g : V → K) :
    ∑ v, bd s t x v * g v = ∑ e, x e * (g (s e) + g (t e)) := by
  simp only [bd, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [bit, mul_add, add_mul, sum_add_distrib]

-- Store the boundary off one vertex and the difference from a chosen representative.
private lemma encode [Fintype V] (v₀ : V) :
    2 ^ Fintype.card E ≤ 2 ^ (Fintype.card V - 1) * Fintype.card (Cy s t) := by
  let T := univ.erase v₀
  let d : (E → K) → (↥T → K) := fun x v => bd s t x v
  have determine (x y : E → K) (h : d x = d y) : bd s t x = bd s t y := by
    have he (v : V) (hv : v ∈ T) : bd s t x v = bd s t y v :=
      congrFun h ⟨v,hv⟩
    have hz (z : E → K) : ∑ v, bd s t z v = 0 := by
      simpa only [mul_one, twice, mul_zero, sum_const_zero] using
        pairSum s t z (fun _ => 1)
    funext v
    by_cases hv : v = v₀
    · subst v
      have hx := hz x
      have hy := hz y
      rw [← add_sum_erase _ _ (mem_univ v₀)] at hx hy
      have hsum : ∑ i ∈ T, bd s t x i = ∑ i ∈ T, bd s t y i := sum_congr rfl he
      rw [hsum] at hx
      exact add_right_cancel (hx.trans hy.symm)
    exact he v (mem_erase.mpr ⟨hv, mem_univ _⟩)
  let r := Function.invFun d
  have hc (x : E → K) : ∀ v, bd s t (x + r (d x)) v = 0 := by
    intro v
    have hr : bd s t (r (d x)) = bd s t x :=
      determine _ _ (Function.invFun_eq ⟨x,rfl⟩)
    have ha (z w : E → K) : bd s t (z + w) v = bd s t z v + bd s t w v := by
      simp [bd, add_mul, sum_add_distrib]
    rw [ha, hr, twice]
  let F : (E → K) → (↥T → K) × Cy s t := fun x => (d x, ⟨_,hc x⟩)
  have hi : Function.Injective F := by
    intro x y h
    have hd : d x = d y := congrArg Prod.fst h
    have hu : x + r (d x) = y + r (d y) := congrArg (fun p => p.2.val) h
    rw [hd] at hu
    exact add_right_cancel hu
  have hh := Fintype.card_le_of_injective F hi
  simpa [Fintype.card_fun, Fintype.card_prod, K, ZMod.card, T, card_erase_of_mem] using hh

private lemma shortCycle (hne : ∀ e, s e ≠ t e)
    (simple : ∀ e f, (s e = s f ∨ s e = t f) → (t e = s f ∨ t e = t f) → e = f)
    (x : E → K) (hx : ∀ v, bd s t x v = 0) (hn : ∃ e, x e ≠ 0) :
    3 ≤ (univ.filter fun e => x e ≠ 0).card := by
  let U := univ.filter fun e => x e ≠ 0
  have hz (v : V) : ∑ e ∈ U, x e * (bit v (s e) + bit v (t e)) = 0 := by
    rw [← hx v]
    unfold bd
    apply sum_subset (filter_subset _ _)
    intro e _ hu
    have : x e = 0 := by simpa [U] using hu
    rw [this, zero_mul]
  have other (e : E) (he : e ∈ U) (v : V) (hv : v = s e ∨ v = t e) :
      ∃ f ∈ U, f ≠ e ∧ (v = s f ∨ v = t f) := by
    by_contra! h
    have heq := hz v
    rw [sum_eq_single_of_mem e he] at heq
    · apply (mem_filter.mp he).2
      rcases hv with rfl | rfl
      · simpa [bit, hne e] using heq
      · simpa [bit, (hne e).symm] using heq
    · intro f hf hfe
      have hh := h f hf hfe
      simp [bit, hh.1, hh.2]
  obtain ⟨e,he⟩ := hn
  have hem : e ∈ U := mem_filter.mpr ⟨mem_univ _, he⟩
  obtain ⟨f,hf,hfe,hs⟩ := other e hem (s e) (.inl rfl)
  obtain ⟨g,hg,hge,ht⟩ := other e hem (t e) (.inr rfl)
  have hfg : f ≠ g := by
    rintro rfl
    exact hfe (simple e f hs ht).symm
  have hsub : ({e,f,g} : Finset E) ⊆ U := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  simpa [hfe.symm,hge.symm,hfg] using card_le_card hsub

-- Count incidences between edges and distinct profiles on active sides.
private lemma count [Fintype V] (hn : 3 ≤ Fintype.card V)
    (hne : ∀ e, s e ≠ t e)
    (simple : ∀ e f, (s e = s f ∨ s e = t f) → (t e = s f ∨ t e = t f) → e = f)
    (a b : E → Cy s t → K) (jump : ∀ e x, a e x + b e x = x.val e)
    (even : ∀ c v, bd s t (fun e => bit c (a e) + bit c (b e)) v = 0) :
    Fintype.card E ≤ 3 * Fintype.card V - 6 := by
  let H := fun (c : Cy s t → K) e => bit c (a e) + bit c (b e)
  let S := univ.filter fun c => ∃ e, H c e ≠ 0
  have upper : 3 * S.card ≤ 2 * Fintype.card E := by
    calc
      _ = ∑ _c ∈ S, 3 := by simp [mul_comm]
      _ ≤ ∑ c ∈ S, (univ.filter fun e => H c e ≠ 0).card := by
        exact sum_le_sum fun c hc => shortCycle s t hne simple _ (even c) (mem_filter.mp hc).2
      _ = ∑ e, (S.filter fun c => H c e ≠ 0).card := by
        simp only [card_eq_sum_ones, sum_filter]
        rw [sum_comm]
      _ ≤ ∑ _e : E, 2 := by
        apply sum_le_sum
        intro e _
        have hs : S.filter (fun c => H c e ≠ 0) ⊆ {a e, b e} := by
          intro c hc
          by_contra h
          simp only [mem_insert, mem_singleton, not_or] at h
          exact (mem_filter.mp hc).2 (by simp [H, bit, h.1, h.2])
        exact (card_le_card hs).trans (card_le_two)
      _ = _ := by simp [mul_comm]
  let c₀ := if h : S.Nonempty then h.choose else 0
  let T := S.erase c₀
  let F : Cy s t → (↥T → K) := fun x c => c.val x + c₀ x
  have hi : Function.Injective F := by
    intro x y hxy
    have he (c : Cy s t → K) (hc : c ∈ S) : c x + c₀ x = c y + c₀ y := by
      by_cases h : c = c₀
      · rw [h, twice, twice]
      exact congrFun hxy ⟨c,mem_erase.mpr ⟨h,hc⟩⟩
    apply Subtype.ext
    funext e
    rw [← jump, ← jump]
    by_cases h : a e = b e
    · rw [h, twice, twice]
    have ha := he (a e) (mem_filter.mpr ⟨mem_univ _,e,by simp [H,bit,h]⟩)
    have hb := he (b e) (mem_filter.mpr ⟨mem_univ _,e,by simp [H,bit,Ne.symm h]⟩)
    rw [add_comm (b e x), add_comm (b e y)] at hb
    rw [← cancel _ (c₀ x), ha, hb, cancel]
  have hcard : Fintype.card (Cy s t) ≤ 2 ^ T.card := by
    simpa [Fintype.card_fun,K,ZMod.card] using Fintype.card_le_of_injective F hi
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have low := (encode s t v).trans (Nat.mul_le_mul_left _ hcard)
  rw [← pow_add] at low
  have hl := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp low
  by_cases h : S.Nonempty
  · have hm : c₀ ∈ S := by simp only [c₀, dif_pos h]; exact h.choose_spec
    have hc : T.card = S.card - 1 := card_erase_of_mem hm
    have := card_pos.mpr h
    omega
  have hc : T.card ≤ S.card := card_le_card (erase_subset _ _)
  have := not_lt.mp (mt card_pos.mp h)
  omega

private abbrev L := ℤ × ℤ

private inductive Bond where
  | hor (i j : ℤ)
  | ver (i j : ℤ)
  deriving DecidableEq

open Bond

private def src : Bond → L
  | hor i j | ver i j => (i,j)

private def dst : Bond → L
  | hor i j => (i+1,j)
  | ver i j => (i,j+1)

private def face : Bond → L
  | hor i j => (i,j-1)
  | ver i j => (i-1,j)

private def grad (g : L → K) (b : Bond) := g (src b) + g (dst b)

private def cut (i x : ℤ) : K := if i < x then 1 else 0

private def vx (i j : ℤ) : Bond → K
  | hor _ _ => 0
  | ver x y => cut i x * bit j y

private def vy (i j : ℤ) : Bond → K
  | hor x y => cut j y * bit i x
  | ver _ _ => 0

private lemma cutStep (i x : ℤ) : cut i x + cut i (x+1) = bit i x := by
  unfold cut bit
  split_ifs <;> first | omega | simp [twice]

private lemma cutShift (i x : ℤ) : cut (i-1) x + cut i x = bit i x := by
  unfold cut bit
  split_ifs <;> first | omega | simp [twice]

private lemma productRule (i j : ℤ) (b : Bond) :
    vx i j b + vy i j b = grad (fun p => cut i p.1 * cut j p.2) b := by
  cases b with
  | hor x y => simp only [vx, vy, grad, src, dst, zero_add, ← add_mul, cutStep, mul_comm]
  | ver x y => simp only [vx, vy, grad, src, dst, add_zero, ← mul_add, cutStep]

private lemma jumpV (i j : ℤ) (b : Bond) :
    vx (i-1) j b + vx i j b = bit (ver i j) b := by
  cases b with
  | hor x y => simp [vx,bit]
  | ver x y =>
    rw [vx, vx, ← add_mul, cutShift]
    by_cases h : i = x <;> simp [bit,h]

private lemma jumpH (i j : ℤ) (b : Bond) :
    vy i (j-1) b + vy i j b = bit (hor i j) b := by
  cases b with
  | ver x y => simp [vy,bit]
  | hor x y =>
    rw [vy, vy, ← add_mul, cutShift, mul_comm]
    by_cases h : i = x <;> simp [bit,h]

private lemma star (i j : ℤ) (b : Bond) :
    grad (bit (i,j)) b =
      bit (hor i j) b + bit (hor (i-1) j) b + (bit (ver i j) b + bit (ver i (j-1)) b) := by
  cases b <;> simp [grad,bit,src,dst,sub_eq_iff_eq_add]

private lemma evalBit (D : Finset Bond) (z : Bond → K)
    (hz : ∀ b, b ∉ D → z b = 0) (a : Bond) :
    ∑ b ∈ D, z b * bit a b = z a := by
  by_cases h : a ∈ D
  · simp [bit,h]
  · simp [bit,h,hz a h]

private lemma around (D : Finset Bond) (g : L → K)
    (hg : ∀ b, b ∉ D → g (face b) = g (src b)) (p : L) :
    ∑ b ∈ D, (g (face b) + g (src b)) * grad (bit p) b = 0 := by
  obtain ⟨i,j⟩ := p
  have he := evalBit D (fun b => g (face b) + g (src b))
    (fun b hb => by rw [hg b hb, twice])
  simp only [star,mul_add,sum_add_distrib,he]
  simp only [face,src]
  generalize g (i,j-1) = a
  generalize g (i,j) = b
  generalize g (i-1,j-1) = c
  generalize g (i-1,j) = d
  calc
    _ = (a+a) + (b+b) + (c+c) + (d+d) := by ac_rfl
    _ = 0 := by simp [twice]

private lemma closedGrid (D : Finset Bond) (g : L → K)
    (hg : ∀ b, b ∉ D → g (face b) = g (src b)) (f : L → K) :
    ∑ b ∈ D, (g (face b) + g (src b)) * grad f b = 0 := by
  let P := D.image src ∪ D.image dst
  have he (p : L) (hp : p ∈ P) : ∑ q ∈ P, bit q p * f q = f p := by
    simp [bit,hp]
  have hh (b) (hb : b ∈ D) : grad f b = ∑ q ∈ P, grad (bit q) b * f q := by
    simp only [grad,add_mul,sum_add_distrib]
    rw [he _ (mem_union_left _ (mem_image_of_mem src hb)),
        he _ (mem_union_right _ (mem_image_of_mem dst hb))]
  calc
    _ = ∑ b ∈ D, ∑ q ∈ P, (g (face b) + g (src b)) * grad (bit q) b * f q := by
      apply sum_congr rfl
      intro b hb
      rw [hh b hb,mul_sum]
      simp only [mul_assoc]
    _ = 0 := by
      rw [sum_comm]
      simp only [← sum_mul,around D g hg,zero_mul,sum_const_zero]

private lemma profiles {A : Type} (D : Finset Bond) (z : A → Bond → K)
    (supp : ∀ x b, b ∉ D → z x b = 0)
    (div : ∀ x g, ∑ b ∈ D, z x b * grad g b = 0) :
    ∃ P : L → A → K, ∀ b x, P (face b) x + P (src b) x = z x b := by
  let P := fun (p : L) x => ∑ b ∈ D, z x b * vx p.1 p.2 b
  have alt (i j : ℤ) (x : A) : P (i,j) x = ∑ b ∈ D, z x b * vy i j b := by
    apply CharTwo.add_eq_zero.mp
    unfold P
    rw [← sum_add_distrib]
    simp only [← mul_add,productRule,div]
  refine ⟨P,fun b x => ?_⟩
  cases b with
  | hor i j =>
    rw [face,src,alt,alt,← sum_add_distrib]
    simp only [← mul_add,jumpH,evalBit D _ (supp x)]
  | ver i j =>
    unfold P
    rw [← sum_add_distrib]
    simp only [face,src,← mul_add,jumpV,evalBit D _ (supp x)]

private def Ends {A : Type} (p q a b : A) :=
  (p = a ∧ q = b) ∨ (p = b ∧ q = a)

private lemma endsSum {A : Type} {p q a b : A} (h : Ends p q a b) (g : A → K) :
    g p + g q = g a + g b := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  exact add_comm _ _

private lemma transfer (D : Finset Bond) (l : L → V) (u : E → Bond)
    (hu : ∀ e, u e ∈ D)
    (ends : ∀ e, Ends (l (src (u e))) (l (dst (u e))) (s e) (t e))
    (P : L → Cy s t → K)
    (flat : ∀ b, b ∉ D ∨ (∀ e, u e ≠ b) → l (src b) ≠ l (dst b) ∨ b ∉ D →
      P (face b) = P (src b))
    (hinj : Function.Injective u) (c : Cy s t → K) (v : V) :
    bd s t (fun e => bit c (P (face (u e))) + bit c (P (src (u e)))) v = 0 := by
  let g := fun p => bit c (P p)
  let f := fun p => bit v (l p)
  have hg (b) (hb : b ∉ D) : g (face b) = g (src b) :=
    congrArg (bit c) (flat b (.inl hb) (.inr hb))
  rw [← closedGrid D g hg f]
  unfold bd
  rw [← sum_subset (s₁ := univ.image u) (s₂ := D) (by
    intro b hb
    obtain ⟨e,_,rfl⟩ := mem_image.mp hb
    exact hu e)]
  · rw [sum_image hinj.injOn]
    apply sum_congr rfl
    intro e _
    exact congrArg (_ * ·) (endsSum (ends e) (bit v)).symm
  intro b _ hb
  by_cases h : l (src b) = l (dst b)
  · simp only [grad,f,h,twice,mul_zero]
  have he := flat b (.inr (fun e h' => hb (mem_image.mpr ⟨e,mem_univ _,h'⟩))) (.inl h)
  simp only [g,he,twice,zero_mul]

-- A walk is recorded by its bond parities on any sufficiently large finite set.
-- The function k specifies the parities between differently labelled vertices.
private def Route (l : L → V) (p q : L) (k : Bond → K) : Prop :=
  ∃ U : Finset Bond, ∀ D : Finset Bond, U ⊆ D → ∃ w : Bond → K,
    (∀ b, b ∉ D → w b = 0) ∧
    (∀ b, l (src b) ≠ l (dst b) → w b = k b) ∧
    ∀ g, ∑ b ∈ D, w b * grad g b = g p + g q

variable {l : L → V} {p q r : L} {k k' : Bond → K}

private lemma stay (l : L → V) (p : L) : Route l p p 0 :=
  ⟨∅,fun _ _ => ⟨0,fun _ _ => rfl,fun _ _ => rfl,by simp [twice]⟩⟩

private lemma reverseRoute (h : Route l p q k) : Route l q p k := by
  unfold Route at *
  simpa only [add_comm] using h

private lemma chain (h : Route l p q k) (h' : Route l q r k') :
    Route l p r (k+k') := by
  obtain ⟨U,hU⟩ := h
  obtain ⟨T,hT⟩ := h'
  refine ⟨U ∪ T,fun D hD => ?_⟩
  obtain ⟨w,hw,ew,gw⟩ := hU D (union_subset_iff.mp hD).1
  obtain ⟨z,hz,ez,gz⟩ := hT D (union_subset_iff.mp hD).2
  refine ⟨w+z,fun b hb => by simp [hw b hb,hz b hb],
    fun b hb => by simp [ew b hb,ez b hb],fun g => ?_⟩
  simp only [Pi.add_apply,add_mul,sum_add_distrib,gw,gz,cancel]

private lemma singleRoute (l : L → V) {b : Bond} (h : Ends (src b) (dst b) p q)
    (hk : ∀ a, l (src a) ≠ l (dst a) → bit b a = k a) : Route l p q k := by
  refine ⟨{b},fun D hD => ⟨bit b,?_,hk,fun g => ?_⟩⟩
  · intro a ha
    have hne : b ≠ a := fun he => ha (he ▸ hD (mem_singleton_self b))
    simp [bit,hne]
  have hb : b ∈ D := hD (mem_singleton_self b)
  simp [bit,hb]
  exact endsSum h g

private lemma gridBound [Fintype V] (hn : 3 ≤ Fintype.card V)
    (hne : ∀ e, s e ≠ t e)
    (simple : ∀ e f, (s e = s f ∨ s e = t f) → (t e = s f ∨ t e = t f) → e = f)
    (l : L → V) (root : V → L) (u : E → Bond)
    (ends : ∀ e, Ends (l (src (u e))) (l (dst (u e))) (s e) (t e))
    (walk : ∀ e, Route l (root (s e)) (root (t e)) (bit (u e))) :
    Fintype.card E ≤ 3 * Fintype.card V - 6 := by
  have hi : Function.Injective u := by
    intro e f h
    have he := ends e
    rw [h] at he
    have hf := ends f
    unfold Ends at he hf
    apply simple <;> grind
  unfold Route at walk
  choose U hU using walk
  let D := univ.image u ∪ univ.biUnion U
  have hu (e) : u e ∈ D := mem_union_left _ (mem_image_of_mem u (mem_univ _))
  have hsub (e) : U e ⊆ D := fun b hb =>
    mem_union_right _ (mem_biUnion.mpr ⟨e,mem_univ _,hb⟩)
  choose w hw ew gw using fun e => hU e D (hsub e)
  let z := fun (x : Cy s t) b => ∑ e, x.val e * w e b
  have supp (x : Cy s t) b (hb : b ∉ D) : z x b = 0 := by
    apply sum_eq_zero
    intro e _
    rw [hw e b hb,mul_zero]
  have div (x : Cy s t) g : ∑ b ∈ D, z x b * grad g b = 0 := by
    simp only [z,sum_mul]
    rw [sum_comm]
    simp only [mul_assoc,← mul_sum,gw]
    rw [← pairSum s t x.val (fun v => g (root v))]
    simp only [x.property,zero_mul,sum_const_zero]
  obtain ⟨P,hP⟩ := profiles D z supp div
  have flat (b) (h : b ∉ D ∨ (∀ e, u e ≠ b)) (h' : l (src b) ≠ l (dst b) ∨ b ∉ D) :
      P (face b) = P (src b) := by
    funext x
    apply CharTwo.add_eq_zero.mp
    rw [hP]
    rcases h with hb | hb
    · exact supp x b hb
    rcases h' with hl | hl
    · apply sum_eq_zero
      intro e _
      rw [ew e b hl]
      simp [bit,hb e]
    exact supp x b hl
  refine count s t hn hne simple (fun e => P (face (u e))) (fun e => P (src (u e)))
    ?_ (transfer s t D l u hu ends P flat hi)
  intro e x
  rw [hP]
  have hl : l (src (u e)) ≠ l (dst (u e)) := by
    have he := ends e
    have := hne e
    unfold Ends at he
    grind
  simp [z,fun f => ew f (u e) hl,bit,hi.eq_iff]

private def Spread (A : Set L) : Prop :=
  ∀ P : L → Prop,
    (∀ p ∈ A, ∀ q ∈ A, (∃ b, Ends (src b) (dst b) p q) → P p → P q) →
    ∀ p ∈ A, ∀ q ∈ A, P p → P q

private lemma internalStep {b : Bond} (h : Ends (src b) (dst b) p q)
    (he : l p = l q) : Route l p q 0 := by
  apply singleRoute l h
  intro a ha
  have hne : b ≠ a := by
    rintro rfl
    apply ha
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂,he]
  simp [bit,hne]

private lemma internalRoute {A : Set L} (hA : Spread A) {v : V}
    (h : ∀ p ∈ A, l p = v) (hp : p ∈ A) (hq : q ∈ A) : Route l p q 0 := by
  refine hA (fun z => Route l p z 0) ?_ p hp q hq (stay l p)
  rintro i hi j hj ⟨b,hb⟩ hr
  simpa only [add_zero] using chain hr (internalStep hb ((h i hi).trans (h j hj).symm))

-- Keep the last exit from the source region while propagating through the middle.
private lemma crossRoute {A M : Set L} {v w : V}
    (hM : Spread M) (hA : ∀ i ∈ A, l i = v ∧ Route l p i 0)
    (h : ∀ i ∈ M, i ∉ A → l i = w)
    (hi : (A ∩ M).Nonempty) (hq : q ∈ M) (hne : q ∉ A) :
    ∃ b, Ends (l (src b)) (l (dst b)) v w ∧ Route l p q (bit b) := by
  let P := fun i => i ∈ A ∨ ∃ b, Ends (l (src b)) (l (dst b)) v w ∧ Route l p i (bit b)
  obtain ⟨i,hia,him⟩ := hi
  suffices P q from this.resolve_left hne
  refine hM P ?_ i him q hq (.inl hia)
  rintro a ha d hd ⟨b,hb⟩ hp
  by_cases hda : d ∈ A
  · exact .inl hda
  right
  have hld := h d hd hda
  by_cases haa : a ∈ A
  · obtain ⟨hla,hra⟩ := hA a haa
    refine ⟨b,?_,?_⟩
    · rcases hb with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [Ends,h₁,h₂,hla,hld]
    · simpa only [zero_add] using chain hra
        (singleRoute (k := bit b) l hb (fun _ _ => rfl))
  obtain ⟨c,hc,hr⟩ := hp.resolve_left haa
  exact ⟨c,hc,by simpa only [add_zero] using chain hr (internalStep hb ((h a ha haa).trans hld.symm))⟩

private lemma blocks [Fintype V] (hn : 3 ≤ Fintype.card V)
    (hne : ∀ e, s e ≠ t e)
    (simple : ∀ e f, (s e = s f ∨ s e = t f) → (t e = s f ∨ t e = t f) → e = f)
    (A : V → Set L) (M : E → Set L)
    (hA : ∀ v, Spread (A v)) (hM : ∀ e, Spread (M e))
    (ha : ∀ v, (A v).Nonempty)
    (aa : ∀ v w, v ≠ w → Disjoint (A v) (A w))
    (mm : ∀ e f, e ≠ f → Disjoint (M e) (M f))
    (ma : ∀ e v, s e ≠ v → t e ≠ v → Disjoint (M e) (A v))
    (hs : ∀ e, (A (s e) ∩ M e).Nonempty)
    (ht : ∀ e, (A (t e) ∩ M e).Nonempty) :
    Fintype.card E ≤ 3 * Fintype.card V - 6 := by
  choose root hr using ha
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have lab (i : L) : ∃ v : V, (∀ w, i ∈ A w → v = w) ∧
      ∀ e, i ∈ M e → i ∉ A (s e) → v = t e := by
    by_cases h : ∃ v, i ∈ A v
    · obtain ⟨v,hv⟩ := h
      refine ⟨v,fun w hw => Classical.byContradiction fun h' =>
        Set.disjoint_left.mp (aa v w h') hv hw,?_⟩
      intro e he he'
      by_contra hh
      exact Set.disjoint_left.mp (ma e v (fun h => he' (h.symm ▸ hv)) (Ne.symm hh)) he hv
    push Not at h
    by_cases k : ∃ e, i ∈ M e
    · obtain ⟨e,he⟩ := k
      refine ⟨t e,fun w hw => (h w hw).elim,fun f hf _ => congrArg t ?_⟩
      exact Classical.byContradiction fun h' => Set.disjoint_left.mp (mm e f h') he hf
    push Not at k
    exact ⟨v₀,fun w hw => (h w hw).elim,fun e he => (k e he).elim⟩
  choose l hl kl using lab
  have step (e) : ∃ b, Ends (l (src b)) (l (dst b)) (s e) (t e) ∧
      Route l (root (s e)) (root (t e)) (bit b) := by
    obtain ⟨j,hj,hjm⟩ := ht e
    have ar (v) (i) (h : i ∈ A v) : Route l (root v) i 0 :=
      internalRoute (hA v) (fun a h' => hl a v h') (hr v) h
    obtain ⟨b,hb,hw⟩ := crossRoute (hM e)
      (fun i h => ⟨hl i (s e) h,ar (s e) i h⟩) (fun i => kl i e)
      (hs e) hjm (fun h => Set.disjoint_left.mp (aa _ _ (hne e)) h hj)
    exact ⟨b,hb,by simpa only [add_zero] using chain hw (reverseRoute (ar _ j hj))⟩
  choose u hu wu using step
  exact gridBound s t hn hne simple l root u hu wu

private abbrev Plane := ℝ × ℝ

private def box (h : ℝ) (p : L) : Set Plane :=
  Metric.ball (h * p.1, h * p.2) h

private def tiles (h : ℝ) (A : Set Plane) : Set L :=
  {p | ∃ x ∈ A, x ∈ box h p}

private lemma inBox (h : ℝ) (p : L) (x : Plane) :
    x ∈ box h p ↔ |x.1 - h * p.1| < h ∧ |x.2 - h * p.2| < h := by
  simp only [box,Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq]

private lemma cover {h : ℝ} (hh : 0 < h) (x : Plane) : ∃ p, x ∈ box h p := by
  have hcoord (z : ℝ) : |z - h * ⌊z/h⌋| < h := by
    have h₁ := (le_div_iff₀ hh).mp (Int.floor_le (z/h))
    have h₂ := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z/h))
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨(⌊x.1/h⌋,⌊x.2/h⌋),(inBox _ _ _).mpr ⟨hcoord _,hcoord _⟩⟩

private lemma closeCoord {h z : ℝ} (hh : 0 < h) {i j : ℤ}
    (hi : |z - h * i| < h) (hj : |z - h * j| < h) :
    i = j ∨ i + 1 = j ∨ j + 1 = i := by
  rw [abs_lt] at hi hj
  have ub : (i : ℝ) < j + 2 := (mul_lt_mul_iff_right₀ hh).mp (by linarith)
  have lb : (j : ℝ) < i + 2 := (mul_lt_mul_iff_right₀ hh).mp (by linarith)
  have u : i < j + 2 := by exact_mod_cast ub
  have d : j < i + 2 := by exact_mod_cast lb
  omega

-- At a shared point the mixed index supplies the intermediate orthogonal step.
private lemma tileSpread {h : ℝ} (hh : 0 < h) {A : Set Plane} (hA : IsPreconnected A) :
    Spread (tiles h A) := by
  intro P step p hp q hq hstart
  by_contra hend
  let U := fun R : L → Prop => ⋃ i, ⋃ (_ : R i), box h i
  have op (R) : IsOpen (U R) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have mem (R) (x) : x ∈ U R ↔ ∃ i, R i ∧ x ∈ box h i := by simp [U]
  have sub : A ⊆ U P ∪ U (fun i => ¬P i) := by
    intro x _
    obtain ⟨i,hi⟩ := cover hh x
    by_cases he : P i
    · exact .inl ((mem _ _).mpr ⟨i,he,hi⟩)
    exact .inr ((mem _ _).mpr ⟨i,he,hi⟩)
  obtain ⟨x,hx,hxp⟩ := hp
  obtain ⟨y,hy,hyq⟩ := hq
  obtain ⟨z,hz,hu,hv⟩ := hA _ _ (op _) (op _) sub
    ⟨x,hx,(mem _ _).mpr ⟨p,hstart,hxp⟩⟩ ⟨y,hy,(mem _ _).mpr ⟨q,hend,hyq⟩⟩
  obtain ⟨⟨i,j⟩,hij,h₁⟩ := (mem _ _).mp hu
  obtain ⟨⟨k,m⟩,hkm,h₂⟩ := (mem _ _).mp hv
  have a := (inBox _ _ _).mp h₁
  have b := (inBox _ _ _).mp h₂
  have hi : (i,j) ∈ tiles h A := ⟨z,hz,h₁⟩
  have hk : (k,m) ∈ tiles h A := ⟨z,hz,h₂⟩
  have hm : (k,j) ∈ tiles h A := ⟨z,hz,(inBox _ _ _).mpr ⟨b.1,a.2⟩⟩
  have mid : P (k,j) := by
    rcases closeCoord hh a.1 b.1 with eq | eq | eq
    · change i = k at eq
      rwa [← eq]
    · exact step _ hi _ hm ⟨hor i j,.inl ⟨rfl,Prod.ext eq rfl⟩⟩ hij
    · exact step _ hi _ hm ⟨hor k j,.inr ⟨rfl,Prod.ext eq rfl⟩⟩ hij
  apply hkm
  rcases closeCoord hh a.2 b.2 with eq | eq | eq
  · change j = m at eq
    rwa [← eq]
  · exact step _ hm _ hk ⟨ver k j,.inl ⟨rfl,Prod.ext rfl eq⟩⟩ mid
  · exact step _ hm _ hk ⟨ver k m,.inr ⟨rfl,Prod.ext rfl eq⟩⟩ mid

open Filter Topology

private lemma separate {A B : Set Plane} (ha : IsCompact A) (hb : IsCompact B)
    (hd : Disjoint A B) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Disjoint (tiles h A) (tiles h B) := by
  by_cases he : (A ×ˢ B).Nonempty
  · obtain ⟨z,hz,hmin⟩ := (ha.prod hb).exists_isMinOn he
      (continuous_fst.dist continuous_snd).continuousOn
    have hp : 0 < dist z.1 z.2 := dist_pos.mpr (fun eq =>
      Set.disjoint_left.mp hd hz.1 (eq.symm ▸ hz.2))
    have hlt : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < dist z.1 z.2 / 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (half_pos hp))
    filter_upwards [hlt] with h hh
    apply Set.disjoint_left.mpr
    rintro p ⟨x,hx,hxp⟩ ⟨y,hy,hyp⟩
    have hm : dist z.1 z.2 ≤ dist x y := hmin (show (x,y) ∈ A ×ˢ B from ⟨hx,hy⟩)
    let c : Plane := (h * p.1, h * p.2)
    have hx' : dist x c < h := hxp
    have hy' : dist y c < h := hyp
    linarith [dist_triangle_right x y c]
  apply Eventually.of_forall
  intro h
  apply Set.disjoint_left.mpr
  rintro p ⟨x,hx,_⟩ ⟨y,hy,_⟩
  exact he ⟨(x,y),hx,hy⟩

private lemma fromCompact [Fintype V] (hn : 3 ≤ Fintype.card V)
    (hne : ∀ e, s e ≠ t e)
    (simple : ∀ e f, (s e = s f ∨ s e = t f) → (t e = s f ∨ t e = t f) → e = f)
    (A : V → Set Plane) (M : E → Set Plane)
    (hA : ∀ v, IsCompact (A v) ∧ IsPreconnected (A v) ∧ (A v).Nonempty)
    (hM : ∀ e, IsCompact (M e) ∧ IsPreconnected (M e))
    (aa : ∀ v w, v ≠ w → Disjoint (A v) (A w))
    (mm : ∀ e f, e ≠ f → Disjoint (M e) (M f))
    (ma : ∀ e v, s e ≠ v → t e ≠ v → Disjoint (M e) (A v))
    (hs : ∀ e, (A (s e) ∩ M e).Nonempty)
    (ht : ∀ e, (A (t e) ∩ M e).Nonempty) :
    Fintype.card E ≤ 3 * Fintype.card V - 6 := by
  have a : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ v w, v ≠ w → Disjoint (tiles h (A v)) (tiles h (A w)) := by
    simp only [eventually_all]
    exact fun v w h => separate (hA v).1 (hA w).1 (aa v w h)
  have m : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ e f, e ≠ f → Disjoint (tiles h (M e)) (tiles h (M f)) := by
    simp only [eventually_all]
    exact fun e f h => separate (hM e).1 (hM f).1 (mm e f h)
  have d : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ e v, s e ≠ v → t e ≠ v →
      Disjoint (tiles h (M e)) (tiles h (A v)) := by
    simp only [eventually_all]
    exact fun e v u w => separate (hM e).1 (hA v).1 (ma e v u w)
  obtain ⟨h,hh,ha,hm,hd⟩ := (eventually_mem_nhdsWithin.and (a.and (m.and d))).exists
  change 0 < h at hh
  have meet {X Y : Set Plane} (hxy : (X ∩ Y).Nonempty) :
      (tiles h X ∩ tiles h Y).Nonempty := by
    obtain ⟨x,hx,hy⟩ := hxy
    obtain ⟨p,hp⟩ := cover hh x
    exact ⟨p,⟨x,hx,hp⟩,x,hy,hp⟩
  refine blocks s t hn hne simple (fun v => tiles h (A v)) (fun e => tiles h (M e))
    (fun v => tileSpread hh (hA v).2.1) (fun e => tileSpread hh (hM e).2)
    ?_ ha hm hd (fun e => meet (hs e)) (fun e => meet (ht e))
  intro v
  obtain ⟨x,hx⟩ := (hA v).2.2
  obtain ⟨p,hp⟩ := cover hh x
  exact ⟨p,x,hx,hp⟩

private def arm (pos : V → Plane) (arc : E → ℝ → Plane) (v : V) : Option E → Set Plane
  | none => {pos v}
  | some e => if s e = v then arc e '' Set.Icc 0 (1/3)
      else if t e = v then arc e '' Set.Icc (2/3) 1 else {pos v}

private def hub (pos : V → Plane) (arc : E → ℝ → Plane) (v : V) :=
  ⋃ i, arm s t pos arc v i

private def middle (arc : E → ℝ → Plane) (e : E) :=
  arc e '' Set.Icc (1/3) (2/3)

private lemma segment (f : ℝ → Plane) (hf : ContinuousOn f (Set.Icc 0 1))
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsCompact (f '' Set.Icc a b) ∧ IsPreconnected (f '' Set.Icc a b) := by
  have hc := hf.mono (Set.Icc_subset_Icc ha hb)
  exact ⟨isCompact_Icc.image_of_continuousOn hc,isPreconnected_Icc.image _ hc⟩

variable (pos : V → Plane) (arc : E → ℝ → Plane)

private lemma hubGood (hc : ∀ e, ContinuousOn (arc e) (Set.Icc 0 1))
    (h₀ : ∀ e, arc e 0 = pos (s e)) (h₁ : ∀ e, arc e 1 = pos (t e)) (v : V) :
    IsCompact (hub s t pos arc v) ∧ IsPreconnected (hub s t pos arc v) ∧
      (hub s t pos arc v).Nonempty := by
  have g (i : Option E) : IsCompact (arm s t pos arc v i) ∧
      IsPreconnected (arm s t pos arc v i) ∧ pos v ∈ arm s t pos arc v i := by
    cases i with
    | none => exact ⟨isCompact_singleton,isPreconnected_singleton,rfl⟩
    | some e =>
      rw [arm]
      split_ifs with h h'
      · have hg := segment _ (hc e) 0 (1/3) le_rfl (by norm_num)
        exact ⟨hg.1,hg.2,0,by norm_num,by rw [h₀,h]⟩
      · have hg := segment _ (hc e) (2/3) 1 (by norm_num) le_rfl
        exact ⟨hg.1,hg.2,1,by norm_num,by rw [h₁,h']⟩
      exact ⟨isCompact_singleton,isPreconnected_singleton,rfl⟩
  exact ⟨isCompact_iUnion (fun i => (g i).1),
    isPreconnected_iUnion ⟨pos v,Set.mem_iInter.mpr fun i => (g i).2.2⟩ (fun i => (g i).2.1),
    pos v,Set.mem_iUnion.mpr ⟨none,(g none).2.2⟩⟩

omit [Fintype E] in
private lemma classify (h₀ : ∀ e, arc e 0 = pos (s e)) (h₁ : ∀ e, arc e 1 = pos (t e))
    {v : V} {x : Plane} (hx : x ∈ hub s t pos arc v) :
    x = pos v ∨ ∃ e u, u ∈ Set.Ioo (0 : ℝ) 1 ∧ arc e u = x ∧
      ((s e = v ∧ u ≤ 1/3) ∨ (t e = v ∧ 2/3 ≤ u)) := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  cases i with
  | none => exact .inl hi
  | some e =>
    rw [arm] at hi
    split_ifs at hi with h h'
    · obtain ⟨u,⟨hu,hu'⟩,rfl⟩ := hi
      rcases hu.eq_or_lt with eq | lt
      · left
        rw [← eq,h₀,h]
      exact .inr ⟨e,u,⟨lt,by linarith⟩,rfl,.inl ⟨h,hu'⟩⟩
    · obtain ⟨u,⟨hu,hu'⟩,rfl⟩ := hi
      rcases hu'.eq_or_lt with eq | lt
      · left
        rw [eq,h₁,h']
      exact .inr ⟨e,u,⟨by linarith,lt⟩,rfl,.inr ⟨h',hu⟩⟩
    exact .inl hi

private lemma drawingBound [Fintype V] (hn : 3 ≤ Fintype.card V)
    (hne : ∀ e, s e ≠ t e)
    (simple : ∀ e f, (s e = s f ∨ s e = t f) → (t e = s f ∨ t e = t f) → e = f)
    (hp : Function.Injective pos)
    (hc : ∀ e, ContinuousOn (arc e) (Set.Icc 0 1))
    (hi : ∀ e, Set.InjOn (arc e) (Set.Icc 0 1))
    (h₀ : ∀ e, arc e 0 = pos (s e)) (h₁ : ∀ e, arc e 1 = pos (t e))
    (avoid : ∀ e v, pos v ∉ arc e '' Set.Ioo 0 1)
    (disj : ∀ e f, e ≠ f → Disjoint (arc e '' Set.Ioo 0 1) (arc f '' Set.Ioo 0 1)) :
    Fintype.card E ≤ 3 * Fintype.card V - 6 := by
  have uniq {x e f} (he : x ∈ arc e '' Set.Ioo 0 1) (hf : x ∈ arc f '' Set.Ioo 0 1) :
      e = f := Classical.byContradiction fun h => Set.disjoint_left.mp (disj e f h) he hf
  have mid (e) : middle arc e ⊆ arc e '' Set.Ioo 0 1 := by
    rintro x ⟨u,⟨hu,hu'⟩,rfl⟩
    exact ⟨u,⟨by linarith,by linarith⟩,rfl⟩
  have cl {v : V} {x : Plane} (hx : x ∈ hub s t pos arc v) := classify s t pos arc h₀ h₁ hx
  refine fromCompact s t hn hne simple (hub s t pos arc) (middle arc)
    (hubGood s t pos arc hc h₀ h₁)
    (fun e => segment _ (hc e) (1/3) (2/3) (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_
  · intro v w hv
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases cl hx with hx | ⟨e,u,hu,he,ha⟩ <;> rcases cl hy with hy | ⟨f,r,hr,hf,hb⟩
    · exact hv (hp (hx.symm.trans hy))
    · exact avoid f v ⟨r,hr,hf.trans hx⟩
    · exact avoid e w ⟨u,hu,he.trans hy⟩
    have eq : e = f := uniq ⟨u,hu,he⟩ ⟨r,hr,hf⟩
    subst f
    have eq := hi e (Set.Ioo_subset_Icc_self hu) (Set.Ioo_subset_Icc_self hr)
      (he.trans hf.symm)
    subst r
    rcases ha with ⟨ha,ha'⟩ | ⟨ha,ha'⟩ <;> rcases hb with ⟨hb,hb'⟩ | ⟨hb,hb'⟩
    · exact hv (ha.symm.trans hb)
    · linarith
    · linarith
    exact hv (ha.symm.trans hb)
  · exact fun e f h => (disj e f h).mono (mid e) (mid f)
  · intro e v hs ht
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hm := mid e hx
    rcases cl hy with hy | ⟨f,r,hr,hf,hb⟩
    · exact avoid e v (hy ▸ hm)
    have eq : e = f := uniq hm ⟨r,hr,hf⟩
    subst f
    exact hb.elim (fun h => hs h.1) (fun h => ht h.1)
  · intro e
    refine ⟨arc e (1/3),Set.mem_iUnion.mpr ⟨some e,?_⟩,1/3,by norm_num,rfl⟩
    rw [arm,if_pos rfl]
    exact ⟨1/3,by norm_num,rfl⟩
  intro e
  refine ⟨arc e (2/3),Set.mem_iUnion.mpr ⟨some e,?_⟩,2/3,by norm_num,rfl⟩
  rw [arm,if_neg (hne e),if_pos rfl]
  exact ⟨2/3,by norm_num,rfl⟩

private lemma edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype (DrawingEdge G)] : Fintype.card (DrawingEdge G) = G.edgeFinset.card := by
  rw [← card_univ]
  refine card_bij (fun e _ => s(e.val.1,e.val.2)) ?_ ?_ ?_
  · intro e _
    rw [SimpleGraph.mem_edgeFinset]
    exact e.property.2
  · intro e _ f _ he
    apply Subtype.ext
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext h.1 h.2
    have h₁ := e.property.1
    have h₂ := f.property.1
    rw [h.1,h.2] at h₁
    exact (lt_asymm h₁ h₂).elim
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ i j =>
    change G.Adj i j at he
    rcases lt_or_gt_of_ne he.ne with h | h
    · exact ⟨⟨(i,j),h,he⟩,mem_univ _,rfl⟩
    exact ⟨⟨(j,i),h,he.symm⟩,mem_univ _,Sym2.eq_swap⟩

end
end GridProof

open Classical GridProof OMA.S_arxiv_2507_12737 in
theorem OMA.solution : OMA.R_arxiv_2507_12737_R1.H1 := by
  intro n G inst hP hn
  obtain ⟨pos,hp,arc,ha,hv,hd⟩ := hP
  let _ : Fintype (DrawingEdge G) := by unfold DrawingEdge; infer_instance
  let s := fun e : DrawingEdge G => e.val.1
  let t := fun e : DrawingEdge G => e.val.2
  have hlt (e) : s e < t e := e.property.1
  have hs (e f) (h : s e = s f ∨ s e = t f) (k : t e = s f ∨ t e = t f) : e = f := by
    have h₁ := hlt e
    have h₂ := hlt f
    apply Subtype.ext
    apply Prod.ext
    · change s e = s f
      omega
    · change t e = t f
      omega
  rw [← edgeCount G]
  simpa only [Fintype.card_fin] using drawingBound s t pos arc (by simpa using hn) (fun e => (hlt e).ne) hs hp
    (fun e => (ha e).1) (fun e => (ha e).2.1) (fun e => (ha e).2.2.1)
    (fun e => (ha e).2.2.2) hv hd
