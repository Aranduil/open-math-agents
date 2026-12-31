import OMAReductions.R_binary_skew_symmetric_broadcast_channel_capacity_R1
import Mathlib

-- Credit: @Qwert-ly
-- Preserves upstream credits: @SkylerIreland (statement), @MonMothma1ABY (reduction)
-- Source: https://arxiv.org/abs/0901.1492
-- Credit: @SkylerIreland
-- Credit: @MonMothma1ABY

noncomputable section
open scoped BigOperators
open Classical Finset Real Filter Topology
open OMA.S_binary_skew_symmetric_broadcast_channel_capacity
open OMA.R_binary_skew_symmetric_broadcast_channel_capacity_R1

namespace MartonArray

variable {A B C I J Q U V X Y Z : Type}

structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  nn : ∀ a, 0 ≤ p a
  mass : ∑ a, p a = 1

namespace Law
variable [Fintype A] [Fintype B] [Fintype C] [Fintype I]

def E (d : Law A) (f : A → ℝ) := ∑ a, d.p a * f a

variable (d : Law A)

lemma mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : d.E f ≤ d.E g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (d.nn a)

lemma const (c : ℝ) : d.E (fun _ => c) = c := by
  rw [E, ← sum_mul, d.mass, one_mul]

lemma add (f g : A → ℝ) : d.E (fun a => f a + g a) = d.E f + d.E g := by
  simp only [E, mul_add, sum_add_distrib]

lemma sub (f g : A → ℝ) : d.E (fun a => f a - g a) = d.E f - d.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

lemma scale (c : ℝ) (f : A → ℝ) : d.E (fun a => c * f a) = c * d.E f := by
  simp only [E, mul_sum, mul_left_comm c]

lemma sums (f : A → B → ℝ) : d.E (fun a => ∑ b, f a b) = ∑ b, d.E (fun a => f a b) := by
  simp only [E, mul_sum]
  rw [sum_comm]

lemma swap (b : Law B) (f : A → B → ℝ) :
    d.E (fun a => b.E (f a)) = b.E (fun x => d.E (fun a => f a x)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

lemma bound {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : d.E f ≤ c :=
  (d.mono (g := fun _ => c) h).trans_eq (d.const c)

lemma pick [Nonempty A] (f : A → ℝ) : ∃ a, f a ≤ d.E f := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ f univ_nonempty
  exact ⟨a,(d.const (f a)).symm.le.trans (d.mono fun x => ha x (mem_univ _))⟩

def uniform (A : Type) [Fintype A] [Nonempty A] : Law A :=
  ⟨fun _ => (Fintype.card A : ℝ)⁻¹, fun _ => by positivity, by
    simp [Fintype.card_ne_zero]⟩

lemma avg [Nonempty A] (f : A → ℝ) : (uniform A).E f = 𝔼 a, f a := by
  simp only [E, uniform, ← mul_sum, expect_eq_sum_div_card, card_univ, div_eq_inv_mul]

def vec [DecidableEq I] (b : I → Law A) : Law (I → A) :=
  ⟨fun f => ∏ i, (b i).p (f i), fun f => prod_nonneg fun i _ => (b i).nn _,
    by rw [← Fintype.prod_sum]; simp [mass]⟩

lemma tensor [DecidableEq I] (b : I → Law A) (f : I → A → ℝ) :
    (vec b).E (fun x => ∏ i, f i (x i)) = ∏ i, (b i).E (f i) := by
  simp only [E, vec, ← prod_mul_distrib, Fintype.prod_sum]

lemma expand (f : A → ℝ) (x : A) :
    f x = ∑ a, f a * (if x = a then (1:ℝ) else 0) := by simp

omit [Fintype A] in
lemma indicator (x a : I → A) :
    (if x = a then (1:ℝ) else 0) = ∏ i, if x i = a i then (1:ℝ) else 0 := by
  split
  next h => simp [h]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

lemma atom (a : A) : d.E (fun x => if x = a then 1 else 0) = d.p a := by
  simp [E]

lemma atom' (a : A) : d.E (fun x => if a = x then 1 else 0) = d.p a := by
  have h : (fun x => if a = x then (1:ℝ) else 0) =
      fun x => if x = a then 1 else 0 := by
    funext x
    by_cases e : a = x
    · simp [e]
    · have hx : x ≠ a := fun h => e h.symm
      simp [e, hx]
  rw [h]
  exact atom d a

lemma reveal [DecidableEq I] (b : I → Law A) (i : I) (f : (I → A) → ℝ) :
    (vec b).E f = (b i).E (fun a => (vec b).E (fun x => f (Function.update x i a))) := by
  have one (y : I → A) :
      (b i).E (fun a => (vec b).E (fun x =>
        if Function.update x i a = y then 1 else 0)) = (vec b).p y := by
    let h := fun a j (z : A) => if (if j = i then a else z) = y j then (1:ℝ) else 0
    have inner (a : A) : (vec b).E (fun x =>
        if Function.update x i a = y then 1 else 0) =
        (if a = y i then (1:ℝ) else 0) * ∏ j ∈ univ.erase i, (b j).p (y j) := by
      have eq (x : I → A) : (if Function.update x i a = y then (1:ℝ) else 0) =
          ∏ j, h a j (x j) := by
        rw [indicator]
        apply prod_congr rfl
        intro j _
        by_cases e : j = i <;> simp [h,e]
      simp_rw [eq]
      rw [tensor b (h a), ← mul_prod_erase univ _ (mem_univ i)]
      congr 1
      · simp [h, const]
      exact prod_congr rfl fun j hj => by simp [h, (mem_erase.mp hj).1, atom]
    simp_rw [inner]
    change (∑ a, (b i).p a * ((if a = y i then (1:ℝ) else 0) *
      ∏ j ∈ univ.erase i, (b j).p (y j))) = ∏ j, (b j).p (y j)
    rw [← mul_prod_erase univ (fun j => (b j).p (y j)) (mem_univ i)]
    simp [ite_mul,mul_ite]
  have hf : f = fun x => ∑ a, f a * (if x = a then (1:ℝ) else 0) := by
    funext x
    rw [expand f x]
    simp
  have atx (x : I → A) : (vec b).E (fun a => if a = x then (1:ℝ) else 0) = (vec b).p x := by
    unfold Law.E
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp only [sums, scale, one, atx]

lemma coord [DecidableEq I] (b : I → Law A) (i : I) (f : A → ℝ) :
    (vec b).E (fun x => f (x i)) = (b i).E f := by
  rw [reveal b i]
  simp only [Function.update_self, const]

def pair (b : Law B) : Law (A × B) :=
  ⟨fun x => d.p x.1 * b.p x.2, fun _ => mul_nonneg (d.nn _) (b.nn _),
   by simp [Fintype.sum_prod_type, ← mul_sum, mass]⟩

lemma pairs (b : Law B) (f : A × B → ℝ) :
    (d.pair b).E f = d.E (fun a => b.E (fun x => f (a,x))) := by
  simp only [E, pair, Fintype.sum_prod_type, mul_sum, mul_assoc]

def map (f : A → B) : Law B :=
  ⟨push f d.p, fun _ => sum_nonneg fun a _ => by split; exact d.nn a; exact le_rfl,
    by unfold push; rw [sum_comm]; simp [mass]⟩

lemma maps (f : A → B) (g : B → ℝ) : (d.map f).E g = d.E (fun a => g (f a)) := by
  simp only [E, map, push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

end Law
open Law


abbrev Book (C I J Q U V : Type) := (C → Q) × (C × I → U) × (C × J → V)
abbrev Key (C I J : Type) := C × I × J

section Books
variable [Fintype Q] [Fintype U] [Fintype V] [Fintype C] [Fintype I] [Fintype J]
variable (q : Law Q) (u : Law U) (v : Law V)

def books (C I J : Type) [Fintype C] [Fintype I] [Fintype J] : Law (Book C I J Q U V) :=
  (vec fun _ => q).pair ((vec fun _ => u).pair (vec fun _ => v))

def plant (k : Key C I J) (a : Q) (b : U) (c : V) (f : Book C I J Q U V) :
    Book C I J Q U V :=
  (Function.update f.1 k.1 a, Function.update f.2.1 (k.1,k.2.1) b,
    Function.update f.2.2 (k.1,k.2.2) c)

def readAt (f : Book C I J Q U V) (k : Key C I J) {T : Type} (g : Q → U → V → T) :=
  g (f.1 k.1) (f.2.1 (k.1,k.2.1)) (f.2.2 (k.1,k.2.2))

lemma planted (k : Key C I J) (g : Book C I J Q U V → ℝ) :
    (books q u v C I J).E g =
    q.E fun a => u.E fun b => v.E fun c =>
      (books q u v C I J).E fun f => g (plant k a b c f) := by
  simp only [books, pairs, plant]
  rw [reveal _ k.1]
  apply congrArg q.E
  funext a
  rw [swap]
  rw [reveal _ (k.1,k.2.1)]
  apply congrArg u.E
  funext b
  rw [swap]
  -- Move the last satellite past the two independent backgrounds.
  simp_rw [show ∀ (x : C → Q) (y : C × I → U),
      (vec (fun _ : C × J => v)).E (fun z =>
        g (Function.update x k.1 a, Function.update y (k.1,k.2.1) b, z)) =
      v.E (fun c => (vec (fun _ : C × J => v)).E (fun z =>
        g (Function.update x k.1 a, Function.update y (k.1,k.2.1) b,
          Function.update z (k.1,k.2.2) c))) from
      fun x y => reveal (fun _ : C × J => v) (k.1,k.2.2) _]
  conv_rhs => rw [swap]
  apply congrArg (vec (fun _ : C => q)).E
  funext x
  rw [swap]

lemma read_other (k l : Key C I J) (a : Q) (b : U) (c : V)
    (g : Q → U → V → ℝ) (h : l.1 ≠ k.1) :
    (books q u v C I J).E (fun f => readAt (plant k a b c f) l g) =
      q.E (fun x => u.E (fun y => v.E (g x y))) := by
  have hi : (l.1,l.2.1) ≠ (k.1,k.2.1) := fun e =>
    h (congrArg (fun p : C × I => p.1) e)
  have hj : (l.1,l.2.2) ≠ (k.1,k.2.2) := fun e =>
    h (congrArg (fun p : C × J => p.1) e)
  simp only [books, pairs, readAt, plant, Function.update_of_ne h,
    Function.update_of_ne hi, Function.update_of_ne hj]
  have ec (x y) := coord (fun _ : C × J => v) (l.1,l.2.2) (g x y)
  have eb (x) := coord (fun _ : C × I => u) (l.1,l.2.1) (fun y => v.E (g x y))
  simp_rw [ec,eb]
  exact coord _ _ (fun x => u.E fun y => v.E (g x y))

structure Weight (u : Law U) (v : Law V) (w : Q → U → V → ℝ) : Prop where
  nn : ∀ a b c, 0 ≤ w a b c
  row : ∀ a b, v.E (w a b) = 1
  col : ∀ a c, u.E (fun b => w a b c) = 1

def cut (D : ℝ) (w : Q → U → V → ℝ) (a : Q) (b : U) (c : V) :=
  if w a b c ≤ D then w a b c else 0

lemma overlap {w : Q → U → V → ℝ} (hw : Weight u v w)
    (k l : Key C I J) (a : Q) (b : U) (c : V) (D : ℝ) (hD : 0 ≤ D) :
    (books q u v C I J).E (fun f => readAt (plant k a b c f) l (cut D w)) ≤
      1 + if l = k then D else 0 := by
  by_cases e : l = k
  · subst l
    apply bound
    intro f
    simp only [readAt,plant,Function.update_self,cut]
    split_ifs with hle <;> linarith
  rw [if_neg e, add_zero]
  refine le_trans ((books q u v C I J).mono (g := fun f =>
    readAt (plant k a b c f) l w) fun f => ?_) ?_
  · unfold readAt cut
    split
    · exact le_rfl
    exact hw.nn _ _ _
  by_cases h : l.1 = k.1
  · simp only [books, pairs, readAt, plant, h, Function.update_self]
    by_cases hj : l.2.2 = k.2.2
    · have hi : (k.1,l.2.1) ≠ (k.1,k.2.1) := fun eq =>
        e (Prod.ext h (Prod.ext (congrArg Prod.snd eq) hj))
      simp only [hj, Function.update_self, Function.update_of_ne hi, const]
      exact (coord _ _ (fun x => w a x c)).le.trans (hw.col a c).le
    have hn : (k.1,l.2.2) ≠ (k.1,k.2.2) := fun eq =>
      hj (congrArg (fun p : C × J => p.2) eq)
    simp only [Function.update_of_ne hn]
    apply bound
    intro f
    apply bound
    intro g
    exact (coord _ _ (w a _)).le.trans (hw.row _ _).le
  rw [read_other q u v k l a b c w h]
  simp only [hw.row, const, le_refl]

-- A receiver uses two exponential tests. A singleton private alphabet
-- needs no within-cloud test. A singleton message needs no tests at all.
structure Tests (q : Law Q) (u : Law U) (Y : Type) (s t : ℝ) where
  hit : Q → U → Y → ℝ
  range : ∀ a b y, hit a b y = 0 ∨ hit a b y = 1
  globalBound : ∀ y, q.E (fun a => u.E (fun b => hit a b y)) ≤ s
  localBound : ∀ a y, u.E (fun b => hit a b y) ≤ t

variable [Fintype A] [Nonempty A] [Nonempty C] [Nonempty I] [Nonempty J]

def decoder {s t : ℝ} (H : Tests q u Y s t) (msg : C → I → A)
    (f : C → Q) (g : C × I → U) (y : Y) : A :=
  if h : ∃ z : C × I, H.hit (f z.1) (g z) y = 1 then
    msg h.choose.1 h.choose.2 else Classical.choice (inferInstance : Nonempty A)

def err {A : Type} (a b : A) : ℝ := if a = b then 0 else 1

omit [Fintype A] [Nonempty A] in
lemma err_range (a b : A) : 0 ≤ err a b ∧ err a b ≤ 1 := by
  unfold err
  split <;> norm_num

omit [Fintype A] [Nonempty C] [Nonempty I] in
lemma pack {s t : ℝ} (H : Tests q u Y s t) (_hs : 0 ≤ s) (_ht : 0 ≤ t)
    (msg : C → I → A) (k : C) (i : I) (a : Q) (b : U) (y : Y)
    (S T : ℝ) (hS : ∀ z j, msg z j ≠ msg k i → s ≤ S)
    (hT : ∀ j, msg k j ≠ msg k i → t ≤ T) (pS : 0 ≤ S) (pT : 0 ≤ T) :
    (vec (fun _ : C => q)).E (fun f => (vec (fun _ : C × I => u)).E fun g =>
      err (decoder q u H msg (Function.update f k a) (Function.update g (k,i) b) y)
        (msg k i)) ≤ 1 - H.hit a b y +
        Fintype.card C * (Fintype.card I : ℝ) * S + Fintype.card I * T := by
  let R := fun (f : C → Q) (g : C × I → U) z j =>
    if msg z j = msg k i then 0 else
      H.hit (Function.update f k a z) (Function.update g (k,i) b (z,j)) y
  have rn (f g z j) : 0 ≤ R f g z j := by
    unfold R
    split
    · exact le_rfl
    rcases H.range (Function.update f k a z) (Function.update g (k,i) b (z,j)) y with e|e
    · simp [e]
    · simp [e]
  have aux (f : C → Q) (g : C × I → U) :
      err (decoder q u H msg (Function.update f k a) (Function.update g (k,i) b) y)
        (msg k i) ≤ 1 - H.hit a b y + ∑ z, ∑ j, R f g z j := by
    have nz := fun z => sum_nonneg (s := univ) fun j _ => rn f g z j
    have np := sum_nonneg (s := univ) fun z _ => nz z
    rcases H.range a b y with e|e
    · exact (err_range _ _).2.trans (by rw [e]; linarith)
    rw [e, sub_self, zero_add]
    have he : ∃ z : C × I, H.hit (Function.update f k a z.1)
        (Function.update g (k,i) b z) y = 1 := ⟨(k,i),by simpa using e⟩
    rw [decoder, dif_pos he, err]
    split
    · exact np
    next h =>
      refine le_trans ?_ (single_le_sum (fun z _ => nz z) (mem_univ he.choose.1))
      refine le_trans ?_ (single_le_sum (fun j _ => rn f g _ j) (mem_univ he.choose.2))
      unfold R
      rw [if_neg h]
      exact he.choose_spec.ge
  refine le_trans (mono _ fun f => mono _ fun g => aux f g) ?_
  simp only [Law.add, const, sums]
  have each (z : C) (j : I) :
      (vec (fun _ : C => q)).E (fun f => (vec (fun _ : C × I => u)).E fun g =>
        R f g z j) ≤ S + if z = k then T else 0 := by
    by_cases e : msg z j = msg k i
    · simp only [R, if_pos e, const]
      split <;> linarith
    have hn : (z,j) ≠ (k,i) := fun eq => e (congrArg (Function.uncurry msg) eq)
    simp only [R, if_neg e, Function.update_of_ne hn]
    have co (w : Q) := coord (fun _ : C × I => u) (z,j) (fun x => H.hit w x y)
    simp_rw [co]
    by_cases hz : z = k
    · subst z
      simp only [Function.update_self, const, if_true]
      linarith [H.localBound a y, hT j e]
    rw [if_neg hz,add_zero]
    simp only [Function.update_of_ne hz]
    exact (coord _ _ (fun x => u.E fun r => H.hit x r y)).le.trans
      ((H.globalBound y).trans (hS _ _ e))
  have hh := sum_le_sum (s := univ) fun z _ => sum_le_sum (s := univ) fun j _ => each z j
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    sum_ite_eq', mem_univ, if_true] at hh
  linarith only [hh]

end Books


section Selection
variable [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype J]
  [Fintype Q] [Fintype U] [Fintype V] [Fintype X] [Fintype Z]
  [Nonempty C] [Nonempty I] [Nonempty J] [Nonempty A] [Nonempty B]
  [Nonempty Q] [Nonempty U] [Nonempty V] [Nonempty X] [Nonempty Z]

def trial (q : Law Q) (u : Law U) (v : Law V) (w : Q → U → V → ℝ)
    (g : Q → U → V → ℝ) :=
  q.E fun a => u.E fun b => v.E fun c => w a b c * g a b c

omit [Nonempty Q] [Nonempty U] [Nonempty V] in
lemma unit_trial (q : Law Q) (u : Law U) (v : Law V) {w : Q → U → V → ℝ}
    (hw : Weight u v w) (x : ℝ) : trial q u v w (fun _ _ _ => x) = x := by
  unfold trial
  simp_rw [show ∀ a b c, w a b c * x = x * w a b c from fun _ _ _ => mul_comm _ _]
  simp only [scale, hw.row, mul_one, const]

-- The quadratic penalty avoids division by a possibly zero list mass.
omit [Nonempty C] [Nonempty I] [Nonempty J] [Nonempty Q] [Nonempty U] [Nonempty V] in
lemma cover (q : Law Q) (u : Law U) (v : Law V) {w : Q → U → V → ℝ}
    (hw : Weight u v w) (D : ℝ) (hd : 0 ≤ D)
    (idx : Z → Key C I J) (hi : Function.Injective idx)
    (loss : Book C I J Q U V → ℝ) (hl : ∀ f, 0 ≤ loss f ∧ loss f ≤ 2)
    (g : Q → U → V → ℝ)
    (hg : ∀ z a b c, (books q u v C I J).E
      (fun f => loss (plant (idx z) a b c f)) ≤ g a b c) :
    (books q u v C I J).E loss ≤
      2 * (D / Fintype.card Z) +
      4 * trial q u v w (fun a b c => if w a b c ≤ D then 0 else 1) +
      2 * trial q u v w g := by
  let d := books q u v C I J
  let W := fun f => (uniform Z).E fun z => readAt f (idx z) (cut D w)
  have second (z a b c) : d.E (fun f => W (plant (idx z) a b c f)) ≤
      1 + D / Fintype.card Z := by
    unfold W
    rw [swap]
    refine le_trans (mono _ fun j => overlap q u v hw (idx z) (idx j) a b c D hd) ?_
    simp only [hi.eq_iff, Law.add, const]
    simp only [avg, expect_eq_sum_div_card, card_univ,
      sum_ite_eq', mem_univ, if_true, le_refl]
  let cost := fun f => 2 * W f - 4 + 2 * loss f
  have point (f) : loss f ≤ 2 + (uniform Z).E (fun z =>
      readAt f (idx z) (cut D w) * cost f) := by
    have id : (uniform Z).E (fun z => readAt f (idx z) (cut D w) * cost f) =
        cost f * W f := by
      simp only [W, E, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [id]
    unfold cost
    rcases le_total (2 * W f) 1 with h|h
    · nlinarith [(hl f).2, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hl f).2),
        sq_nonneg (W f)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (hl f).1, sq_nonneg (1 - W f)]
  refine (d.mono point).trans ?_
  rw [Law.add, const, swap]
  have step (z : Z) : d.E (fun f => readAt f (idx z) (cut D w) * cost f) ≤
      trial q u v w (fun _ _ _ => 2 * (D / Fintype.card Z) - 2) +
      4 * trial q u v w (fun a b c => if w a b c ≤ D then 0 else 1) +
      2 * trial q u v w g := by
    unfold d
    rw [planted q u v (idx z)]
    unfold trial
    simp only [← scale, ← Law.add]
    apply mono
    intro a
    apply mono
    intro b
    apply mono
    intro c
    have h := hg z a b c
    have np : 0 ≤ g a b c :=
      ((d.const 0).symm.le.trans (d.mono fun f => (hl (plant (idx z) a b c f)).1)).trans h
    simp only [readAt,plant,Function.update_self,cut]
    by_cases e : w a b c ≤ D
    · simp only [if_pos e, scale]
      have hc : d.E (fun f => cost (plant (idx z) a b c f)) ≤
          2 * (D / Fintype.card Z) - 2 + 2 * g a b c := by
        simp only [cost, Law.add, Law.sub, scale, const]
        linarith only [second z a b c,h]
      linarith! only [mul_le_mul_of_nonneg_left hc (hw.nn a b c)]
    simp only [if_neg e, zero_mul, const]
    have hd' : 0 ≤ D / (Fintype.card Z : ℝ) := by positivity
    nlinarith only [mul_nonneg (hw.nn a b c) hd', mul_nonneg (hw.nn a b c) np, hw.nn a b c]
  have hh := (uniform Z).bound step
  rw [unit_trial q u v hw] at hh
  linarith only [hh]

structure Side (q : Law Q) (u : Law U) (C I A Y : Type) [Fintype C] [Fintype I] where
  msg : C → I → A
  S : ℝ
  T : ℝ
  s : ℝ
  t : ℝ
  ns : 0 ≤ s
  nt : 0 ≤ t
  nS : 0 ≤ S
  nT : 0 ≤ T
  H : Tests q u Y s t
  out : ∀ k i z j, msg z j ≠ msg k i → s ≤ S
  inn : ∀ k i j, msg k j ≠ msg k i → t ≤ T

def Side.pen {q : Law Q} {u : Law U} (h : Side q u C I A Y) :=
  (Fintype.card C : ℝ) * Fintype.card I * h.S + Fintype.card I * h.T

variable (q : Law Q) (u : Law U) (v : Law V)

omit [Nonempty C] [Nonempty I] [Nonempty J] in
lemma selectCode {w : Q → U → V → ℝ} (hw : Weight u v w) (D : ℝ) (hd : 0 ≤ D)
    (F : Side q u C I A X) (G : Side q v C J B X)
    (idx : A → B → Z → Key C I J) (hi : ∀ i j, Function.Injective (idx i j))
    (fi : ∀ i j z, F.msg (idx i j z).1 (idx i j z).2.1 = i)
    (gj : ∀ i j z, G.msg (idx i j z).1 (idx i j z).2.2 = j)
    (x : Q → U → V → X) (y z : X → X → X) :
    ∃ (enc : A → B → X) (d : X → A) (e : X → B),
    (𝔼 i, 𝔼 j, 𝔼 r, (err (d (y (enc i j) r)) i + err (e (z (enc i j) r)) j)) ≤
      2 * (D / Fintype.card Z) +
      4 * trial q u v w (fun a b c => if w a b c ≤ D then 0 else 1) +
      2 * trial q u v w (fun a b c =>
        (uniform X).E (fun r => 1 - F.H.hit a b (y (x a b c) r)) + F.pen +
        ((uniform X).E (fun r => 1 - G.H.hit a c (z (x a b c) r)) + G.pen)) := by
  let μ := books q u v C I J
  let d := fun (f : Book C I J Q U V) => decoder q u F.H F.msg f.1 f.2.1
  let e := fun (f : Book C I J Q U V) => decoder q v G.H G.msg f.1 f.2.2
  let L := fun f i j t => (uniform X).E fun r =>
    err (d f (y t r)) i + err (e f (z t r)) j
  have minL (f i j) : ∃ t, ∀ s, L f i j t ≤ L f i j s := by
    obtain ⟨t,_,h⟩ := exists_min_image univ (L f i j) univ_nonempty
    exact ⟨t,fun s => h s (mem_univ s)⟩
  choose enc he using minL
  obtain ⟨f,hf⟩ := μ.pick fun f => (uniform A).E fun i =>
    (uniform B).E fun j => L f i j (enc f i j)
  refine ⟨enc f,d f,e f,?_⟩
  simp only [L,avg] at hf
  refine hf.trans ?_
  simp only [← avg]
  rw [swap]
  apply bound
  intro i
  rw [swap]
  apply bound
  intro j
  change μ.E (fun f => L f i j (enc f i j)) ≤ _
  apply cover q u v hw D hd (idx i j) (hi i j)
  · intro g
    constructor
    · exact ((uniform X).const 0).symm.le.trans (mono _ fun r =>
        add_nonneg (err_range _ _).1 (err_range _ _).1)
    exact bound _ fun r => by
      exact (add_le_add (err_range _ _).2 (err_range _ _).2).trans (by norm_num)
  intro m a b c
  let k := idx i j m
  refine le_trans (μ.mono fun f => he (plant k a b c f) i j (x a b c)) ?_
  unfold L
  rw [swap]
  conv_rhs =>
    rw [← const (uniform X) F.pen, ← const (uniform X) G.pen, ← Law.add, ← Law.add,
      ← Law.add]
  apply mono
  intro r
  rw [Law.add]
  apply add_le_add
  · have h := pack q u F.H F.ns F.nt F.msg k.1 k.2.1 a b (y (x a b c) r)
      F.S F.T (F.out _ _) (F.inn _ _) F.nS F.nT
    rw [show F.msg k.1 k.2.1 = i from fi i j m, add_assoc] at h
    simpa only [μ,books,pairs,d,plant,const,Side.pen] using h
  have h := pack q v G.H G.ns G.nt G.msg k.1 k.2.2 a c (z (x a b c) r)
    G.S G.T (G.out _ _) (G.inn _ _) G.nS G.nT
  rw [show G.msg k.1 k.2.2 = j from gj i j m, add_assoc] at h
  simpa only [μ,books,pairs,e,plant,const,Side.pen] using h

end Selection


abbrev Bit := Fin 2
abbrev Word (n : ℕ) (A : Type) := Fin n → A

section Exponents
variable [Fintype Q] [Fintype U] [Fintype V] [Fintype A] [Fintype B]
  [Nonempty Q] [Nonempty U] [Nonempty V] [Nonempty A]

def iid (d : Law A) (n : ℕ) : Law (Word n A) := vec fun _ => d

def block (g : Q → U → V → ℝ) {n : ℕ} (a : Word n Q) (b : Word n U) (c : Word n V) :=
  ∑ i, g (a i) (b i) (c i)

def wt (w : Q → U → V → ℝ) {n : ℕ} (a : Word n Q) (b : Word n U) (c : Word n V) :=
  ∏ i, w (a i) (b i) (c i)

variable (q : Law Q) (u : Law U) (v : Law V) {w : Q → U → V → ℝ}

omit [Fintype Q] [Nonempty Q] [Nonempty U] [Nonempty V] in
lemma wt_ok (hw : Weight u v w) (n : ℕ) :
    Weight (iid u n) (iid v n) (wt w) := by
  refine ⟨fun _ _ _ => prod_nonneg fun _ _ => hw.nn _ _ _,?_,?_⟩
  · intro a b
    unfold wt iid
    rw [tensor _ (fun i => w (a i) (b i))]
    simp [hw.row]
  intro a c
  unfold wt iid
  rw [tensor _ (fun i b => w (a i) b (c i))]
  simp [hw.col]

def mean (w : Q → U → V → ℝ) (g : Q → U → V → Bit → ℝ) :=
  trial q u v w fun a b c => (uniform Bit).E (g a b c)

lemma uni_vec (n : ℕ) : uniform (Word n A) = iid (uniform A) n := by
  have ext (d e : Law (Word n A)) (h : d.p = e.p) : d = e := by
    cases d
    cases e
    simp_all
  apply ext
  funext f
  simp [uniform, iid, vec, Word]

omit [Nonempty A] in
lemma derivE (d : Law A) (f : A → ℝ → ℝ) (g : A → ℝ)
    (h : ∀ a, HasDerivAt (f a) (g a) 0) :
    HasDerivAt (fun s => d.E (fun a => f a s)) (d.E g) 0 :=
  HasDerivAt.fun_sum fun a _ => (h a).const_mul _

omit [Nonempty Q] [Nonempty U] [Nonempty V] in
lemma tail (hw : Weight u v w) (g : Q → U → V → Bit → ℝ)
    (hg : 0 < mean q u v w g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, trial (iid q n) (iid u n) (iid v n) (wt w)
      (fun a b c => (uniform (Word n Bit)).E fun r =>
        if (∑ i, g (a i) (b i) (c i) (r i)) < 0 then 1 else 0) < ε := by
  let F := fun s => mean q u v w fun a b c r => exp (s * (-g a b c r))
  have hd : HasDerivAt F (mean q u v w (fun a b c r => -g a b c r)) 0 := by
    unfold F mean trial
    apply derivE
    intro a
    apply derivE
    intro b
    apply derivE
    intro c
    apply HasDerivAt.const_mul
    apply derivE
    intro r
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (-g a b c r)).exp
  have hn : mean q u v w (fun a b c r => -g a b c r) < 0 := by
    simpa only [mean,trial,E,mul_neg,sum_neg_distrib] using neg_neg_of_pos hg
  have hl := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hn)
  obtain ⟨s,hs,hl'⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and hl).exists
  have h0 : F 0 = 1 := by
    simp only [F,mean,zero_mul,exp_zero,const,unit_trial q u v hw]
  change s⁻¹ • (F (0+s) - F 0) < (0:ℝ) at hl'
  rw [zero_add,h0,smul_eq_mul] at hl'
  have h1 := sub_neg.mp (neg_of_mul_neg_right hl' (by positivity))
  have hp : 0 ≤ F s := by
    unfold F mean trial
    simp only [E]
    refine sum_nonneg fun a _ => mul_nonneg (q.nn a) ?_
    refine sum_nonneg fun b _ => mul_nonneg (u.nn b) ?_
    refine sum_nonneg fun c _ => mul_nonneg (v.nn c) ?_
    refine mul_nonneg (hw.nn a b c) ?_
    exact sum_nonneg fun r _ => mul_nonneg ((uniform Bit).nn r) (exp_pos _).le
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hp h1).eventually
    (gt_mem_nhds he)] with n h
  apply lt_of_le_of_lt _ h
  let H := fun a b c r => exp (s * (-g a b c r))
  have eq : F s ^ n = trial (iid q n) (iid u n) (iid v n) (wt w)
      (fun a b c => (uniform (Word n Bit)).E fun r => ∏ i, H (a i) (b i) (c i) (r i)) := by
    rw [uni_vec]
    have er (a : Word n Q) (b : Word n U) (c : Word n V) :=
      tensor (fun _ => uniform Bit) (fun i => H (a i) (b i) (c i))
    have ec (a : Word n Q) (b : Word n U) := tensor (fun _ => v)
      (fun i c => w (a i) (b i) c * (uniform Bit).E (H (a i) (b i) c))
    have eb (a : Word n Q) := tensor (fun _ => u)
      (fun i b => v.E fun c => w (a i) b c * (uniform Bit).E (H (a i) b c))
    unfold trial iid wt
    simp_rw [er, ← prod_mul_distrib, ec, eb, tensor (fun _ : Fin n => q)
      (fun _ a => u.E fun b => v.E fun c => w a b c * (uniform Bit).E (H a b c))]
    simp only [prod_const,card_univ,Fintype.card_fin]
    rfl
  rw [eq]
  unfold trial
  apply mono
  intro a
  apply mono
  intro b
  apply mono
  intro c
  apply mul_le_mul_of_nonneg_left _ ((wt_ok u v hw n).nn _ _ _)
  apply mono
  intro r
  simp only [H, ← Real.exp_sum, ← mul_sum, sum_neg_distrib]
  split
  next h => exact Real.one_le_exp (mul_nonneg hs.le (neg_nonneg.mpr h.le))
  exact (exp_pos _).le

structure Metric (q : Law Q) (u : Law U) where
  full : Q → U → Bit → ℝ
  priv : Q → U → Bit → ℝ
  norm : ∀ y, q.E (fun a => u.E fun b => exp (full a b y)) ≤ 1
  cond : ∀ a y, u.E (fun b => exp (priv a b y)) ≤ 1

def test (H : Metric q u) (R S : ℝ) (n : ℕ) :
    Tests (iid q n) (iid u n) (Word n Bit) (exp (-(n*R))) (exp (-(n*S))) where
  hit a b y := if n*R ≤ block H.full a b y ∧ n*S ≤ block H.priv a b y then 1 else 0
  range := by intros; split <;> simp
  globalBound := by
    intro y
    have norm : (iid q n).E (fun a => (iid u n).E fun b =>
        exp (block H.full a b y)) ≤ 1 := by
      have inner (a : Word n Q) := tensor (fun _ => u)
        (fun i b => exp (H.full (a i) b (y i)))
      simp only [block, iid, Real.exp_sum, inner]
      rw [tensor _ (fun i a => u.E fun b => exp (H.full a b (y i)))]
      exact prod_le_one (fun _ _ => by
        unfold E; exact sum_nonneg fun _ _ => mul_nonneg (q.nn _) (sum_nonneg fun _ _ =>
          mul_nonneg (u.nn _) (exp_pos _).le)) (fun i _ => H.norm _)
    have h := mul_le_mul_of_nonneg_left norm (exp_pos (-(n*R))).le
    rw [mul_one, ← scale] at h
    refine le_trans (mono _ fun a => ?_) h
    rw [← scale]
    apply mono
    intro b
    rw [← Real.exp_add]
    split
    next e => exact Real.one_le_exp (by linarith [e.1])
    exact (exp_pos _).le
  localBound := by
    intro a y
    have norm : (iid u n).E (fun b => exp (block H.priv a b y)) ≤ 1 := by
      simp only [block, iid, Real.exp_sum]
      rw [tensor _ (fun i b => exp (H.priv (a i) b (y i)))]
      exact prod_le_one (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (u.nn _) (exp_pos _).le)
        (fun i _ => H.cond _ _)
    have h := mul_le_mul_of_nonneg_left norm (exp_pos (-(n*S))).le
    rw [mul_one, ← scale] at h
    refine le_trans (mono _ fun b => ?_) h
    rw [← Real.exp_add]
    split
    next e => exact Real.one_le_exp (by linarith [e.2])
    exact (exp_pos _).le

end Exponents


-- The two common parts have rates a and b. Excess redundancy above a
-- satellite's budget is spent on independent trials of the whole cloud.
structure Split (r s A B C D E : ℝ) where
  a : ℝ
  b : ℝ
  l : ℝ
  k : ℝ
  t : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  ar : a ≤ r
  bs : b ≤ s
  hl : 0 ≤ l
  hk : 0 ≤ k
  ht : 0 ≤ t
  cov : E < t + l + k
  f : r = 0 ∨ r + b + t + l < A
  g : s = 0 ∨ s + a + t + k < B
  i : a = r ∨ r - a + l < C
  j : b = s ∨ s - b + k < D

lemma allocate {r x C : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (hC : 0 ≤ C) :
    ∃ a l t : ℝ, 0 ≤ a ∧ a ≤ r ∧ 0 ≤ l ∧ 0 ≤ t ∧ l + t = x ∧
      a + t ≤ max 0 (r + x - C) ∧ (a = r ∨ r - a + l ≤ C) := by
  by_cases h : C ≤ x
  · exact ⟨r,C,x-C,hr,le_rfl,hC,by linarith,by ring,
      le_trans (by linarith : r + (x-C) ≤ r+x-C) (le_max_right _ _),Or.inl rfl⟩
  refine ⟨max 0 (r+x-C),x,0,le_max_left _ _,max_le hr (by linarith),hx,le_rfl,
    add_zero _,by simp,Or.inr ?_⟩
  linarith [le_max_right 0 (r+x-C)]

lemma split_rates {r s A B C D E : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : 0 ≤ E) (h1 : r = 0 ∨ r < A) (h2 : s = 0 ∨ s < B)
    (h3 : r = 0 ∨ s = 0 ∨ r+s+E < A+D)
    (h4 : r = 0 ∨ s = 0 ∨ r+s+E < B+C)
    (h5 : r = 0 ∨ s = 0 ∨ r+s+E < A+B) :
    Nonempty (Split r s A B C D E) := by
  by_cases e : r = 0
  · exact ⟨⟨0,s,E+1,0,0,le_rfl,hs,e.ge,le_rfl,by linarith,le_rfl,le_rfl,
      by linarith,Or.inl e,by simpa using h2,Or.inl e.symm,Or.inl rfl⟩⟩
  by_cases d : s = 0
  · exact ⟨⟨r,0,0,E+1,0,hr,le_rfl,le_rfl,d.ge,le_rfl,by linarith,le_rfl,
      by linarith,by simpa using h1,Or.inl d,Or.inl rfl,Or.inl d.symm⟩⟩
  simp only [e,d,false_or] at h1 h2 h3 h4 h5
  obtain ⟨z,hz,hz'⟩ := exists_between (show 0 < min (A+D-(r+s+E))
    (min (B+C-(r+s+E)) (A+B-(r+s+E))) from
      lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hz1 : z < A + D - (r + s + E) := (lt_min_iff.mp hz').1
  have hz2 : z < B + C - (r + s + E) :=
    (lt_min_iff.mp (lt_min_iff.mp hz').2).1
  have hz3 : z < A + B - (r + s + E) :=
    (lt_min_iff.mp (lt_min_iff.mp hz').2).2
  have hα : 0 < A - r := by linarith
  have hβ : 0 < B - s := by linarith
  have hden : 0 < (A - r) + (B - s) := by linarith
  have hS0 : 0 ≤ E + z/2 := by linarith [hz.le]
  have hSlt : E + z/2 < (A - r) + (B - s) := by linarith
  let x := (E + z/2) * (A - r) / ((A - r) + (B - s))
  let y := (E + z/2) * (B - s) / ((A - r) + (B - s))
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hS0 hα.le) hden.le
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg hS0 hβ.le) hden.le
  have hxlt : x < A - r := by
    unfold x
    rw [div_lt_iff₀ hden]
    nlinarith [mul_lt_mul_of_pos_left hSlt hα]
  have hylt : y < B - s := by
    unfold y
    rw [div_lt_iff₀ hden]
    nlinarith [mul_lt_mul_of_pos_left hSlt hβ]
  have hxy : x + y = E + z/2 := by
    have hmul : (E + z/2) * (A - r) + (E + z/2) * (B - s) =
        (E + z/2) * ((A - r) + (B - s)) := by ring
    unfold x y
    rw [← add_div, hmul, mul_div_cancel_right₀ _ hden.ne']
  obtain ⟨a,l,t,ha,ar,hl,ht,ex,at',ai⟩ :=
    allocate hr hx0 (le_max_left 0 (C-z/4))
  obtain ⟨b,k,v,hb,bs,hk,hv,ey,bv,bj⟩ :=
    allocate hs hy0 (le_max_left 0 (D-z/4))
  refine ⟨⟨a,b,l,k,t+v,ha,hb,ar,bs,hl,hk,add_nonneg ht hv,
    by linarith [ex,ey,hxy,hz],Or.inr ?_,Or.inr ?_,?_,?_⟩⟩
  · have hrel : r + b + (t + v) + l = r + x + (b + v) := by linarith [ex]
    rw [hrel]
    by_cases hm : s + y - max 0 (D - z/4) ≤ 0
    · have hmax : max 0 (s + y - max 0 (D - z/4)) = 0 := max_eq_left hm
      have hbv : b + v ≤ 0 := by linarith [bv, hmax]
      linarith [hxlt, hbv]
    · have hmax : max 0 (s + y - max 0 (D - z/4)) =
          s + y - max 0 (D - z/4) := max_eq_right (le_of_not_ge hm)
      have hbv : b + v ≤ s + y - max 0 (D - z/4) := by linarith [bv, hmax]
      linarith [hbv, le_max_right (0:ℝ) (D - z/4), hxy, hz1]
  · have hrel : s + a + (t + v) + k = s + y + (a + t) := by linarith [ey]
    rw [hrel]
    by_cases hm : r + x - max 0 (C - z/4) ≤ 0
    · have hmax : max 0 (r + x - max 0 (C - z/4)) = 0 := max_eq_left hm
      have hat : a + t ≤ 0 := by linarith [at', hmax]
      linarith [hylt, hat]
    · have hmax : max 0 (r + x - max 0 (C - z/4)) =
          r + x - max 0 (C - z/4) := max_eq_right (le_of_not_ge hm)
      have hat : a + t ≤ r + x - max 0 (C - z/4) := by linarith [at', hmax]
      linarith [hat, le_max_right (0:ℝ) (C - z/4), hxy, hz2]
  · rcases ai with h|h
    · exact Or.inl h
    by_cases hc : C - z/4 ≤ 0
    · have hmax : max 0 (C - z/4) = 0 := max_eq_left hc
      exact Or.inl (by linarith [h, hmax])
    · have hmax : max 0 (C - z/4) = C - z/4 := max_eq_right (le_of_not_ge hc)
      exact Or.inr (by linarith [h, hmax, hz])
  · rcases bj with h|h
    · exact Or.inl h
    by_cases hd : D - z/4 ≤ 0
    · have hmax : max 0 (D - z/4) = 0 := max_eq_left hd
      exact Or.inl (by linarith [h, hmax])
    · have hmax : max 0 (D - z/4) = D - z/4 := max_eq_right (le_of_not_ge hd)
      exact Or.inr (by linarith [h, hmax, hz])

def countAt (n : ℕ) (r : ℝ) := Nat.max 1 ⌊exp (n*r)⌋₊
abbrev Idx (n : ℕ) (r : ℝ) := Fin (countAt n r)
local instance idxNe (n : ℕ) (r : ℝ) : Nonempty (Idx n r) :=
  ⟨⟨0,le_max_left 1 _⟩⟩

lemma count_bounds {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (countAt n r : ℝ) ≤ exp (n*r) ∧ n*r - log 2 ≤ log (countAt n r) := by
  have l : 0 < log 2 := Real.log_pos (by norm_num)
  have h := message_bounds (div_nonneg hr l.le) n
  have eq : (n:ℝ) * (r / log 2) * log 2 = n*r := by field_simp
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_comm (log 2),eq] at h
  exact h

lemma zero_idx (n : ℕ) (i j : Idx n 0) : i = j := by
  have h : countAt n 0 = 1 := by simp [countAt]
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

lemma decay {r s ε : ℝ} (h : r < s) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (n*r) * exp (-(n*s)) < ε := by
  have h' : exp (r-s) < 1 := exp_lt_one_iff.mpr (by linarith)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le h').eventually
    (gt_mem_nhds he)] with n hn
  rwa [← exp_add, ← sub_eq_add_neg, ← mul_sub, Real.exp_nat_mul]

lemma miss {Q U V : Type} [Fintype Q] [Fintype U] [Fintype V]
    [Nonempty Q] [Nonempty U] [Nonempty V]
    (q : Law Q) (u : Law U) (v : Law V) {w : Q → U → V → ℝ}
    (hw : Weight u v w) (g h : Q → U → V → Bit → ℝ)
    {R S ε : ℝ} (hr : R < mean q u v w g) (hs : S < mean q u v w h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, trial (iid q n) (iid u n) (iid v n) (wt w)
      (fun a b c => (uniform (Word n Bit)).E fun r => 1 -
        (if n*R ≤ ∑ i, g (a i) (b i) (c i) (r i) ∧
            n*S ≤ ∑ i, h (a i) (b i) (c i) (r i) then 1 else 0)) < ε + ε := by
  have shift (f : Q → U → V → Bit → ℝ) (d : ℝ) (hd : d < mean q u v w f) :
      0 < mean q u v w (fun a b c r => f a b c r - d) := by
    have hh := sub_pos.mpr hd
    have e := unit_trial q u v hw d
    unfold mean trial at hh ⊢
    unfold trial at e
    simp only [Law.sub,const,mul_sub]
    rw [e]
    exact hh
  filter_upwards [tail q u v hw _ (shift g R hr) he,
    tail q u v hw _ (shift h S hs) he] with n hn hm
  refine lt_of_le_of_lt ?_ (add_lt_add hn hm)
  unfold trial
  simp only [← Law.add, ← mul_add]
  apply mono
  intro a
  apply mono
  intro b
  apply mono
  intro c
  apply mul_le_mul_of_nonneg_left _ ((wt_ok u v hw n).nn _ _ _)
  apply mono
  intro r
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases hC : (∑ i, g (a i) (b i) (c i) (r i)) < (n:ℝ)*R
  · have hA : ¬ ((n:ℝ)*R ≤ ∑ i, g (a i) (b i) (c i) (r i)) := by linarith
    have hAB : ¬ ((n:ℝ)*R ≤ ∑ i, g (a i) (b i) (c i) (r i) ∧
        (n:ℝ)*S ≤ ∑ i, h (a i) (b i) (c i) (r i)) := fun h => hA h.1
    by_cases hD : (∑ i, h (a i) (b i) (c i) (r i)) < (n:ℝ)*S
    · norm_num [hC, hD, hAB]
    · norm_num [hC, hD, hAB]
  · have hA : (n:ℝ)*R ≤ ∑ i, g (a i) (b i) (c i) (r i) := by linarith
    by_cases hD : (∑ i, h (a i) (b i) (c i) (r i)) < (n:ℝ)*S
    · have hB : ¬ ((n:ℝ)*S ≤ ∑ i, h (a i) (b i) (c i) (r i)) := by linarith
      have hAB : ¬ ((n:ℝ)*R ≤ ∑ i, g (a i) (b i) (c i) (r i) ∧
          (n:ℝ)*S ≤ ∑ i, h (a i) (b i) (c i) (r i)) := fun h => hB h.2
      norm_num [hC, hD, hAB]
    · have hB : (n:ℝ)*S ≤ ∑ i, h (a i) (b i) (c i) (r i) := by linarith
      have hAB : ((n:ℝ)*R ≤ ∑ i, g (a i) (b i) (c i) (r i) ∧
          (n:ℝ)*S ≤ ∑ i, h (a i) (b i) (c i) (r i)) := ⟨hA, hB⟩
      norm_num [hC, hD, hAB]


abbrev Cloud (n : ℕ) (a b t : ℝ) := (Idx n a × Idx n b) × Idx n t
abbrev Sat (n : ℕ) (r a l : ℝ) := Idx n (r-a) × Idx n l
abbrev Msg (n : ℕ) (r a : ℝ) := Idx n a × Idx n (r-a)

lemma margins {r a l H : ℝ} (h : a = r ∨ r-a+l < H) :
    ∃ S, S < H ∧ (a = r ∨ r-a+l < S) := by
  rcases h with e|e
  · exact ⟨H-1,by linarith,Or.inl e⟩
  obtain ⟨S,hk,hs⟩ := exists_between e
  exact ⟨S,hs,Or.inr hk⟩

lemma full_margin {r b t l H : ℝ} (h : r = 0 ∨ r+b+t+l < H) :
    ∃ S, S < H ∧ (r = 0 ∨ r+b+t+l < S) := by
  rcases h with e|e
  · exact ⟨H-1,by linarith,Or.inl e⟩
  obtain ⟨S,hk,hs⟩ := exists_between e
  exact ⟨S,hs,Or.inr hk⟩

lemma packCost {r a b t l R S ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hl : 0 ≤ l) (ar : a ≤ r) (he : 0 < ε)
    (hR : r = 0 ∨ r+b+t+l < R) (hS : a = r ∨ r-a+l < S) :
    ∀ᶠ n : ℕ in atTop,
      (Fintype.card (Cloud n a b t) : ℝ) * Fintype.card (Sat n r a l) *
        (if r = 0 then 0 else exp (-(n*R))) +
      Fintype.card (Sat n r a l) * (if a = r then 0 else exp (-(n*S))) < ε+ε := by
  have f : ∀ᶠ n : ℕ in atTop, exp (n*(r+b+t+l)) *
      (if r = 0 then 0 else exp (-(n*R))) < ε := by
    by_cases e : r = 0
    · exact Eventually.of_forall fun n => by simp [e,he]
    simpa only [if_neg e] using decay (hR.resolve_left e) he
  have g : ∀ᶠ n : ℕ in atTop, exp (n*(r-a+l)) *
      (if a = r then 0 else exp (-(n*S))) < ε := by
    by_cases e : a = r
    · exact Eventually.of_forall fun n => by simp [e,he]
    simpa only [if_neg e] using decay (hS.resolve_left e) he
  filter_upwards [f,g] with n hn hm
  have sat : (Fintype.card (Sat n r a l) : ℝ) ≤ exp (n*(r-a+l)) := by
    simp only [Sat,Idx,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_add,exp_add]
    exact mul_le_mul (count_bounds (sub_nonneg.mpr ar) n).1 (count_bounds hl n).1
      (by positivity) (exp_pos _).le
  have cl : (Fintype.card (Cloud n a b t) : ℝ) ≤ exp (n*(a+b+t)) := by
    simp only [Cloud,Idx,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_add,exp_add]
    exact mul_le_mul (mul_le_mul (count_bounds ha n).1 (count_bounds hb n).1
      (by positivity) (exp_pos _).le) (count_bounds ht n).1 (by positivity) (by positivity)
  have hh := mul_le_mul cl sat (by positivity) (exp_pos _).le
  rw [← exp_add,show (n:ℝ)*(a+b+t)+n*(r-a+l) = n*(r+b+t+l) by ring] at hh
  exact add_lt_add (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh (by split <;> positivity)) hn)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right sat (by split <;> positivity)) hm)

lemma coverCost {t l k R ε : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) (hk : 0 ≤ k)
    (h : R < t+l+k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (n*R) /
      Fintype.card (Idx n t × Idx n l × Idx n k) < ε := by
  filter_upwards [decay h (div_pos he (exp_pos (3 * log 2)))] with n hn
  have hp (x : ℝ) : 0 < (countAt n x : ℝ) := by
    exact_mod_cast (show 0 < countAt n x from le_max_left 1 _)
  simp only [Idx,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  rw [div_eq_mul_inv, ← Real.exp_log (mul_pos (hp t) (mul_pos (hp l) (hp k))),
    ← exp_neg, ← exp_add, Real.log_mul (hp t).ne' (mul_pos (hp l) (hp k)).ne',
    Real.log_mul (hp l).ne' (hp k).ne']
  rw [lt_div_iff₀ (exp_pos _), ← exp_add, ← exp_add] at hn
  exact lt_of_le_of_lt (exp_le_exp.mpr (by
    linarith only [(count_bounds ht n).2,(count_bounds hl n).2,(count_bounds hk n).2])) hn

section Coding
variable [Fintype Q] [Fintype U] [Fintype V] [Nonempty Q] [Nonempty U] [Nonempty V]
variable (q : Law Q) (u : Law U) (v : Law V) {w : Q → U → V → ℝ}

omit [Nonempty Q] [Nonempty U] [Nonempty V] in
lemma overload (hw : Weight u v w) (hp : ∀ a b c, 0 < w a b c)
    {R ε : ℝ} (hr : mean q u v w (fun a b c _ => log (w a b c)) < R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, trial (iid q n) (iid u n) (iid v n) (wt w)
      (fun a b c => if wt w a b c ≤ exp (n*R) then 0 else 1) < ε := by
  have h : 0 < mean q u v w (fun a b c _ => R - log (w a b c)) := by
    have e := unit_trial q u v hw R
    unfold mean trial at hr ⊢
    unfold trial at e
    simp only [const,mul_sub,Law.sub] at hr ⊢
    rw [e]
    exact sub_pos.mpr hr
  filter_upwards [tail q u v hw _ h he] with n hn
  have eq (a : Word n Q) (b : Word n U) (c : Word n V) :
      wt w a b c = exp (∑ i, log (w (a i) (b i) (c i))) := by
    rw [Real.exp_sum]
    simp [wt,Real.exp_log (hp _ _ _)]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    const,sub_neg] at hn
  have hfun : (fun (a : Word n Q) (b : Word n U) (c : Word n V) =>
        if wt w a b c ≤ exp (n*R) then (0:ℝ) else 1) =
      (fun (a : Word n Q) (b : Word n U) (c : Word n V) =>
        if (n:ℝ)*R < ∑ i, log (w (a i) (b i) (c i)) then 1 else 0) := by
    funext a b c
    by_cases h : (n:ℝ)*R < ∑ i, log (w (a i) (b i) (c i))
    · have h' : ¬ (wt w a b c ≤ exp (n*R)) := by
        intro hw
        rw [eq a b c] at hw
        exact (not_lt_of_ge (Real.exp_le_exp.mp hw)) h
      simp [h, h']
    · have hle : (∑ i, log (w (a i) (b i) (c i))) ≤ (n:ℝ)*R := le_of_not_gt h
      have h' : wt w a b c ≤ exp (n*R) := by
        rw [eq a b c]
        exact Real.exp_le_exp.mpr hle
      simp [h, h']
  simpa only [hfun] using hn

lemma idx_eq {n : ℕ} {x : ℝ} (h : x = 0) (i j : Idx n x) : i = j := by
  subst x
  exact zero_idx _ _ _

def mkSide {r a l R S : ℝ} {P : Type} [Fintype P]
    (H : Metric q u) (n : ℕ) (proj : P → Idx n a) (ha : 0 ≤ a) (ar : a ≤ r) :
    Side (iid q n) (iid u n) P (Sat n r a l) (Msg n r a) (Word n Bit) where
  msg k i := (proj k,i.1)
  S := if r = 0 then 0 else exp (-(n*R))
  T := if a = r then 0 else exp (-(n*S))
  s := exp (-(n*R))
  t := exp (-(n*S))
  ns := (exp_pos _).le
  nt := (exp_pos _).le
  nS := by split <;> positivity
  nT := by split <;> positivity
  H := test q u H R S n
  out := by
    intro k i z j h
    split
    next e =>
      have ea : a = 0 := by linarith
      have ez : r-a = 0 := by linarith
      exact False.elim (h (Prod.ext (idx_eq ea _ _) (idx_eq ez _ _)))
    exact le_rfl
  inn := by
    intro k i j h
    split
    next e =>
      have ez : r-a = 0 := by linarith
      exact False.elim (h (Prod.ext rfl (by exact idx_eq ez _ _)))
    exact le_rfl


def channelScore (x : Q → U → V → Bit) (f : Q → U → Bit → ℝ) :=
  fun a b c (r : Bit) => f a b (x a b c ⊓ r)

def otherScore (x : Q → U → V → Bit) (f : Q → V → Bit → ℝ) :=
  fun a b c (r : Bit) => f a c (x a b c ⊔ r)

lemma coding (hw : Weight u v w) (hp : ∀ a b c, 0 < w a b c)
    (x : Q → U → V → Bit) (F : Metric q u) (G : Metric q v)
    {r s ε : ℝ} (he : 0 < ε)
    (p : Split r s (mean q u v w (channelScore x F.full))
      (mean q u v w (otherScore x G.full)) (mean q u v w (channelScore x F.priv))
      (mean q u v w (otherScore x G.priv)) (mean q u v w (fun a b c _ => log (w a b c)))) :
    ∀ᶠ n : ℕ in atTop,
    ∃ (enc : Msg n r p.a → Msg n s p.b → Word n Bit)
      (d : Word n Bit → Msg n r p.a) (e : Word n Bit → Msg n s p.b),
      (𝔼 i, 𝔼 j, 𝔼 z, (err (d (enc i j ⊓ z)) i + err (e (enc i j ⊔ z)) j)) < 23*ε := by
  obtain ⟨R,hR,rR⟩ := full_margin p.f
  obtain ⟨S,hS,sS⟩ := full_margin p.g
  obtain ⟨T,hT,rT⟩ := margins p.i
  obtain ⟨W,hW,sW⟩ := margins p.j
  obtain ⟨D,hD,dD⟩ := exists_between p.cov
  filter_upwards [packCost p.ha p.hb p.ht p.hl p.ar he rR rT,
    packCost p.hb p.ha p.ht p.hk p.bs he sS sW,
    coverCost p.ht p.hl p.hk dD he,overload q u v hw hp hD he,
    miss q u v hw (channelScore x F.full) (channelScore x F.priv) hR hT he,
    miss q u v hw (otherScore x G.full) (otherScore x G.priv) hS hW he]
    with n hf hg hc hd hm hn
  let f := mkSide q u (r := r) (l := p.l) (R := R) (S := T)
    F n (fun c : Cloud n p.a p.b p.t => c.1.1) p.ha p.ar
  let g := mkSide q v (r := s) (l := p.k) (R := S) (S := W)
    G n (fun c : Cloud n p.a p.b p.t => c.1.2) p.hb p.bs
  have pf : f.pen < ε+ε := hf
  have pg : g.pen < ε+ε := by
    have eq : Fintype.card (Cloud n p.b p.a p.t) = Fintype.card (Cloud n p.a p.b p.t) := by
      simp only [Cloud,Fintype.card_prod,mul_comm (Fintype.card (Idx n p.b))]
    rw [eq] at hg
    exact hg
  let key := fun (i : Msg n r p.a) (j : Msg n s p.b)
    (z : Idx n p.t × Idx n p.l × Idx n p.k) =>
      (((i.1,j.1),z.1),(i.2,z.2.1),(j.2,z.2.2))
  have inj : ∀ i j, Function.Injective (key i j) := by
    intro i j a b h
    exact Prod.ext (congrArg (fun z => z.1.2) h)
      (Prod.ext (congrArg (fun z => z.2.1.2) h) (congrArg (fun z => z.2.2.2) h))
  obtain ⟨enc,d,e,h⟩ := selectCode (iid q n) (iid u n) (iid v n) (wt_ok u v hw n)
    (exp (n*D)) (exp_pos _).le f g key inj (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun a b c i => x (a i) (b i) (c i)) (· ⊓ ·) (· ⊔ ·)
  refine ⟨enc,d,e,h.trans_lt ?_⟩
  have plus (a b : Word n Q → Word n U → Word n V → ℝ) :
      trial (iid q n) (iid u n) (iid v n) (wt w)
        (fun i j k => a i j k + b i j k) =
      trial (iid q n) (iid u n) (iid v n) (wt w) a +
      trial (iid q n) (iid u n) (iid v n) (wt w) b := by
    simp only [trial,mul_add,Law.add]
  rw [plus,plus,plus,unit_trial _ _ _ (wt_ok u v hw n) f.pen,
    unit_trial _ _ _ (wt_ok u v hw n) g.pen]
  exact lt_of_lt_of_le (add_lt_add (add_lt_add (mul_lt_mul_of_pos_left hc (by norm_num : (0:ℝ)<2))
    (mul_lt_mul_of_pos_left hd (by norm_num : (0:ℝ)<4)))
    (mul_lt_mul_of_pos_left (add_lt_add (add_lt_add hm pf) (add_lt_add hn pg))
      (by norm_num : (0:ℝ)<2))) (by linarith only [he])

end Coding


section Entropy
variable [Fintype A] [Fintype B] [Fintype C] [Fintype Q] [Fintype U] [Fintype V]
variable (d : Law A)

def prob (f : A → B) := (d.map f).p
def lp (f : A → B) (a : A) := log (prob d f (f a))

lemma prob_eq (f : A → B) (b : B) :
    prob d f b = d.E (fun a => if f a = b then 1 else 0) := by
  rw [← maps d f (fun x => if x = b then 1 else 0),atom]
  rfl

lemma prob_pos (f : A → B) (b : B) (h : ∃ a, f a = b ∧ 0 < d.p a) :
    0 < prob d f b := by
  obtain ⟨a,e,ha⟩ := h
  rw [prob_eq,E]
  refine lt_of_lt_of_le ?_ (single_le_sum (fun x _ =>
    mul_nonneg (d.nn x) (by split <;> norm_num)) (mem_univ a))
  simpa [e]

lemma project (f : A → B) (g : B → C) (c : C) :
    prob d (fun a => g (f a)) c = ∑ b, if g b = c then prob d f b else 0 := by
  rw [prob_eq,← maps d f (fun b => if g b = c then 1 else 0)]
  simp [E,prob]

lemma fiber (f : A → B) (g : A → C) (b : B) :
    ∑ c, prob d (fun x => (f x,g x)) (b,c) = prob d f b := by
  simp only [prob_eq,E]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases e : f x = b <;> simp [e,mul_ite]

lemma fiber' (f : A → B) (g : A → C) (c : C) :
    ∑ b, prob d (fun x => (f x,g x)) (b,c) = prob d g c := by
  simp only [prob_eq,E]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases e : g x = c <;> simp [e,mul_ite]

lemma entropy (f : A → B) :
    ent (push f d.p) * log 2 = -d.E (lp d f) := by
  have l : log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  change ent (d.map f).p * log 2 = -d.E (fun a => log ((d.map f).p (f a)))
  rw [← maps d f (fun b => log ((d.map f).p b))]
  simp [ent,E,Finset.sum_mul,div_mul_cancel₀ _ l,Real.negMulLog_eq_neg]

lemma compose_push (f : A → B) (g : B → C) :
    push g (push f d.p) = push (fun a => g (f a)) d.p := by
  funext c
  exact (project d f g c).symm

lemma info (f : A → B) (g : A → C) :
    mi (push (fun a => (f a,g a)) d.p) * log 2 =
    d.E (fun a => lp d (fun x => (f x,g x)) a - lp d f a - lp d g a) := by
  rw [mi,compose_push,compose_push,sub_mul,add_mul,entropy,entropy,entropy,Law.sub,Law.sub]
  ring

lemma conditional (f : A → B) (g : A → C) (h : A → Q) :
    cmi (push (fun a => (f a,g a,h a)) d.p) * log 2 =
    d.E (fun a => lp d (fun x => ((h x,f x),g x)) a + lp d h a -
      lp d (fun x => (h x,f x)) a - lp d (fun x => (h x,g x)) a) := by
  rw [cmi,compose_push,compose_push,compose_push,sub_mul,sub_mul,add_mul,
    entropy,entropy,entropy,entropy,Law.sub,Law.sub,Law.add]
  have e (i : A → B) (j : A → Q) :
      lp d (fun x => (i x,j x)) = lp d (fun x => (j x,i x)) := by
    funext a
    simp only [lp,prob_eq,Prod.mk.injEq,and_comm]
  have e' : lp d (fun x => (g x,h x)) = lp d (fun x => (h x,g x)) := by
    funext a
    simp only [lp,prob_eq,Prod.mk.injEq,and_comm]
  have e'' : lp d (fun x => (f x,g x,h x)) = lp d (fun x => ((h x,f x),g x)) := by
    funext a
    simp only [lp,prob_eq,Prod.mk.injEq,and_comm,and_left_comm]
  try dsimp only
  rw [e f h,e',e'']
  ring

lemma positiveKL (f : A → ℝ) (h : d.E (fun a => exp (-f a)) ≤ 1) :
    0 ≤ d.E f := by
  have hh := d.mono (f := fun a => 1 - f a) (g := fun a => exp (-f a))
    fun a => by linarith [Real.add_one_le_exp (-f a)]
  rw [Law.sub,const] at hh
  linarith

def kernel (f : A → Q) (g : A → U) (h : ∀ a, 0 < prob d f a) (a : Q) : Law U :=
  ⟨fun b => prob d (fun x => (f x,g x)) (a,b) / prob d f a,
   fun b => div_nonneg ((d.map _).nn _) (h a).le,by
     rw [← Finset.sum_div,fiber,div_self (h a).ne']⟩

lemma kernel_E (f : A → Q) (g : A → U) (h : ∀ a, 0 < prob d f a) (a : Q)
    (F : Q → U → ℝ) :
    prob d f a * (kernel d f g h a).E (F a) =
      ∑ b, prob d (fun x => (f x,g x)) (a,b) * F a b := by
  simp only [kernel,E,mul_sum]
  apply sum_congr rfl
  intro b _
  field_simp [(h a).ne']

lemma joint_E (f : A → Q) (g : A → U) (h : ∀ a, 0 < prob d f a)
    (F : Q → U → ℝ) :
    (d.map f).E (fun a => (kernel d f g h a).E (F a)) = d.E (fun x => F (f x) (g x)) := by
  change (∑ a, prob d f a * (kernel d f g h a).E (F a)) = d.E (fun x => F (f x) (g x))
  have eq (a) := kernel_E d f g h a F
  simp_rw [eq]
  rw [← maps d (fun x => (f x,g x)) (fun p : Q × U => F p.1 p.2)]
  change (∑ a, ∑ b, prob d (fun x => (f x,g x)) (a,b) * F a b) =
    ∑ p : Q × U, prob d (fun x => (f x,g x)) p * F p.1 p.2
  exact (Fintype.sum_prod_type (fun p : Q × U =>
    prob d (fun x => (f x,g x)) p * F p.1 p.2)).symm

-- Absolute and conditional information densities use the same numerator.
lemma metric_exists (f : A → Q) (g : A → U) (y : A → Bit)
    (hf : ∀ a, 0 < prob d f a) (hg : ∀ a, 0 < prob d (fun x => (f x,g x)) a)
    (hy : ∀ z, 0 < prob d y z)
    (hj : ∀ a, 0 < prob d (fun x => ((f x,g x),y x)) a)
    (hk : ∀ a, 0 < prob d (fun x => (f x,y x)) a) :
    ∃ L M : Q → U → Bit → ℝ,
      (∀ z, (d.map f).E (fun a => (kernel d f g hf a).E fun b => exp (L a b z)) ≤ 1) ∧
      (∀ a z, (kernel d f g hf a).E (fun b => exp (M a b z)) ≤ 1) ∧
      d.E (fun x => L (f x) (g x) (y x)) =
        mi (push (fun x => ((f x,g x),y x)) d.p) * log 2 ∧
      d.E (fun x => M (f x) (g x) (y x)) =
        cmi (push (fun x => (g x,y x,f x)) d.p) * log 2 ∧
      d.E (fun x => M (f x) (g x) (y x)) ≤ d.E (fun x => L (f x) (g x) (y x)) := by
  let p := prob d f
  let b := prob d (fun x => (f x,g x))
  let k := prob d (fun x => (f x,y x))
  let j := prob d (fun x => ((f x,g x),y x))
  let L := fun a u z => log (j ((a,u),z)) - log (b (a,u)) - log (prob d y z)
  let M := fun a u z => log (j ((a,u),z)) + log (p a) - log (b (a,u)) - log (k (a,z))
  refine ⟨L,M,?_,?_,(info d _ _).symm,(conditional d g y f).symm,?_⟩
  · intro z
    rw [joint_E d f g hf (fun a u => exp (L a u z)),
      ← maps d (fun x => (f x,g x)) (fun t => exp (L t.1 t.2 z))]
    change (∑ t, b t * exp (L t.1 t.2 z)) ≤ 1
    have id (t : Q × U) : b t * exp (L t.1 t.2 z) = j (t,z) / prob d y z := by
      have h : 0 < b t := hg _
      unfold L
      rw [exp_sub,exp_sub,exp_log (show 0 < j (t,z) from hj _),exp_log h,exp_log (hy _)]
      field_simp
    simp_rw [id]
    unfold j
    rw [← Finset.sum_div,fiber',div_self (hy z).ne']
  · intro a z
    have id (u : U) : (kernel d f g hf a).p u * exp (M a u z) =
        j ((a,u),z) / k (a,z) := by
      have h : 0 < b (a,u) := hg _
      have h' : 0 < p a := hf _
      change b (a,u) / p a * exp _ = _
      unfold M
      rw [exp_sub,exp_sub,exp_add,exp_log (show 0 < j ((a,u),z) from hj _),
        exp_log h',exp_log h,exp_log (show 0 < k (a,z) from hk _)]
      field_simp
    have eq : ∑ u, j ((a,u),z) = k (a,z) := by
      unfold j k
      simp only [prob_eq,E]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases h : f i = a <;> by_cases h' : y i = z <;> simp [h,h',mul_ite]
    unfold E
    simp_rw [id]
    rw [← Finset.sum_div,eq,div_self (show 0 < k (a,z) from hk _).ne']
  rw [← sub_nonneg,← Law.sub]
  apply positiveKL
  have id (x : A) : exp (-(L (f x) (g x) (y x) - M (f x) (g x) (y x))) =
      p (f x) * prob d y (y x) / k (f x,y x) := by
    unfold L M
    rw [show ∀ z b c a e : ℝ, -(z-b-c-(z+a-b-e)) = a+c-e by intros; ring,
      exp_sub,exp_add,exp_log (show 0 < p (f x) from hf _),exp_log (hy _),
      exp_log (show 0 < k (f x,y x) from hk _)]
  simp_rw [id]
  rw [← maps d (fun x => (f x,y x)) (fun t => p t.1 * prob d y t.2 / k t)]
  change (∑ t, k t * (p t.1 * prob d y t.2 / k t)) ≤ 1
  have hn (t) : k t ≠ 0 := (hk t).ne'
  have cancel (t : Q × Bit) : k t * (p t.1 * prob d y t.2 / k t) =
      p t.1 * prob d y t.2 := by field_simp [hn t]
  simp only [cancel,Fintype.sum_prod_type,← mul_sum]
  simp [p,prob,mass]

end Entropy


section Correlation
variable [Fintype A] [Fintype Q] [Fintype U] [Fintype V]
    (d : Law A) (f : A → Q) (g : A → U) (h : A → V) (x : A → Bit)
    (hf : ∀ a, 0 < prob d f a)
    (hg : ∀ a, 0 < prob d (fun z => (f z,g z)) a)
    (hh : ∀ a, 0 < prob d (fun z => (f z,h z)) a)
    (ht : ∀ a, 0 < prob d (fun z => ((f z,g z),h z)) a)

def ratio (a : Q) (b : U) (c : V) :=
  prob d (fun z => ((f z,g z),h z)) ((a,b),c) * prob d f a /
    (prob d (fun z => (f z,g z)) (a,b) * prob d (fun z => (f z,h z)) (a,c))

include hg hh ht hf in
lemma ratio_mean :
    d.E (fun z => log (ratio d f g h (f z) (g z) (h z))) =
      cmi (push (fun z => (g z,h z,f z)) d.p) * log 2 ∧
    0 ≤ d.E (fun z => log (ratio d f g h (f z) (g z) (h z))) := by
  constructor
  · rw [conditional]
    apply congrArg d.E
    funext z
    unfold ratio lp
    rw [log_div (mul_ne_zero (ht _).ne' (hf _).ne') (mul_ne_zero (hg _).ne' (hh _).ne'),
      log_mul (ht _).ne' (hf _).ne',log_mul (hg _).ne' (hh _).ne']
    ring
  apply positiveKL
  let P := prob d (fun z => ((f z,g z),h z))
  let F := fun t : (Q × U) × V => exp (-log (ratio d f g h t.1.1 t.1.2 t.2))
  rw [← maps d (fun z => ((f z,g z),h z)) F]
  change (∑ t, P t * F t) ≤ 1
  have eq (a : Q) (b : U) (c : V) :
      P ((a,b),c) * F ((a,b),c) =
      (kernel d f g hf a).p b * prob d (fun z => (f z,h z)) (a,c) := by
    have hp : 0 < ratio d f g h a b c :=
      div_pos (mul_pos (ht _) (hf _)) (mul_pos (hg _) (hh _))
    unfold F
    try dsimp only
    rw [exp_neg,exp_log hp]
    simp only [ratio,P,kernel]
    field_simp [(ht ((a,b),c)).ne',(hf a).ne',(hg (a,b)).ne',(hh (a,c)).ne']
  simp only [Fintype.sum_prod_type,eq,← mul_sum,fiber,← sum_mul,mass,one_mul]
  exact (d.map f).mass.le

abbrev Aux (Q U V : Type) := (Q → V) × (((Q × U) × V) → Bit)
def satV := (vec (kernel d f h hf)).pair
  (vec (kernel d (fun z => ((f z,g z),h z)) x ht))
def weight (a : Q) (b : Q → U) (c : Aux Q U V) := ratio d f g h a (b a) (c.1 a)
def input (a : Q) (b : Q → U) (c : Aux Q U V) := c.2 ((a,b a),c.1 a)

include hg hh ht hf in
lemma weight_ok :
    Weight (vec (kernel d f g hf)) (satV d f g h x hf ht) (weight d f g h) ∧
    ∀ a b c, 0 < weight d f g h a b c := by
  have hp (a b c) : 0 < weight d f g h a b c :=
    div_pos (mul_pos (ht _) (hf _)) (mul_pos (hg _) (hh _))
  let P := prob d (fun z => ((f z,g z),h z))
  refine ⟨⟨fun a b c => (hp a b c).le,?_,?_⟩,hp⟩
  · intro a b
    simp only [satV,pairs,weight,const]
    rw [coord _ a (ratio d f g h a (b a))]
    have eq (c) : (kernel d f h hf a).p c * ratio d f g h a (b a) c =
        P ((a,b a),c) / prob d (fun z => (f z,g z)) (a,b a) := by
      simp only [P,kernel,ratio]
      field_simp [(hf a).ne',(hh (a,c)).ne',(hg (a,b a)).ne']
    unfold E
    simp_rw [eq]
    unfold P
    rw [← Finset.sum_div,fiber,div_self (hg _).ne']
  intro a c
  unfold weight
  rw [coord _ a (fun b => ratio d f g h a b (c.1 a))]
  have eq (b) : (kernel d f g hf a).p b * ratio d f g h a b (c.1 a) =
      P ((a,b),c.1 a) / prob d (fun z => (f z,h z)) (a,c.1 a) := by
    simp only [P,kernel,ratio]
    field_simp [(hf a).ne',(hh (a,c.1 a)).ne',(hg (a,b)).ne']
  have sumP : ∑ b, P ((a,b),c.1 a) = prob d (fun z => (f z,h z)) (a,c.1 a) := by
    unfold P
    simp only [prob_eq,E]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases e : f i = a <;> by_cases e' : h i = c.1 a <;> simp [e,e',mul_ite]
  unfold E
  simp_rw [eq]
  rw [← Finset.sum_div,sumP,div_self (hh _).ne']

include hg hh ht hf in
lemma transfer (F : Q → U → V → Bit → ℝ) :
    trial (d.map f) (vec (kernel d f g hf)) (satV d f g h x hf ht) (weight d f g h)
      (fun a b c => F a (b a) (c.1 a) (input a b c)) =
    d.E (fun z => F (f z) (g z) (h z) (x z)) := by
  let t := fun z => ((f z,g z),h z)
  let K := kernel d t x ht
  let R := fun a b c => ratio d f g h a b c * (K ((a,b),c)).E (F a b c)
  have inner (a : Q) (b : Q → U) :
      (satV d f g h x hf ht).E (fun c => weight d f g h a b c *
        F a (b a) (c.1 a) (input a b c)) = (kernel d f h hf a).E (R a (b a)) := by
    rw [satV,pairs,← coord (kernel d f h hf) a (R a (b a))]
    apply congrArg (vec (kernel d f h hf)).E
    funext c
    unfold weight input
    try dsimp only
    rw [scale,coord _ ((a,b a),c a) (F a (b a) (c a))]
  have mid (a : Q) := coord (kernel d f g hf) a
    (fun b => (kernel d f h hf a).E (R a b))
  unfold trial
  simp_rw [inner,mid]
  rw [← joint_E d t x ht (fun p => F p.1.1 p.1.2 p.2)]
  change (∑ a, prob d f a * ∑ b, (kernel d f g hf a).p b *
      ∑ c, (kernel d f h hf a).p c * R a b c) =
    ∑ p, prob d t p * (K p).E (F p.1.1 p.1.2 p.2)
  simp only [Fintype.sum_prod_type,mul_sum,R]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  simp only [kernel,ratio,t]
  field_simp [(hf a).ne',(hg (a,b)).ne',(hh (a,c)).ne']

end Correlation


def Good (r s : ℝ) :=
  ∃ a b : ℝ, 0 ≤ a ∧ a ≤ r ∧ 0 ≤ b ∧ b ≤ s ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (enc : Msg n r a → Msg n s b → Word n Bit)
      (d : Word n Bit → Msg n r a) (e : Word n Bit → Msg n s b),
      (𝔼 i, 𝔼 j, 𝔼 z, (err (d (enc i j ⊓ z)) i + err (e (enc i j ⊔ z)) j)) < 23*ε

section Source
variable [Fintype Q] [Fintype U] [Fintype V] [Nonempty Q] [Nonempty U] [Nonempty V]
abbrev Src (Q U V : Type) := Q × U × V × Bit
abbrev Obs (Q U V : Type) := Src Q U V × Bit

def fq (z : Obs Q U V) := z.1.1
def fu (z : Obs Q U V) := z.1.2.1
def fv (z : Obs Q U V) := z.1.2.2.1
def fx (z : Obs Q U V) := z.1.2.2.2
def fy (z : Obs Q U V) := fx z ⊓ z.2
def fz (z : Obs Q U V) := fx z ⊔ z.2

def slack (r s A B C D E : ℝ) :=
  (r = 0 ∨ r < A) ∧ (s = 0 ∨ s < B) ∧
  (r = 0 ∨ s = 0 ∨ r+s+E < A+D) ∧ (r = 0 ∨ s = 0 ∨ r+s+E < B+C)

def feasible (r s : ℝ) (P : Src Q U V → ℝ) :=
  let d := fun z : Obs Q U V => P z.1 * (Fintype.card Bit : ℝ)⁻¹
  slack r s
    (mi (push (fun z => ((fq z,fu z),fy z)) d) * log 2)
    (mi (push (fun z => ((fq z,fv z),fz z)) d) * log 2)
    (cmi (push (fun z => (fu z,fy z,fq z)) d) * log 2)
    (cmi (push (fun z => (fv z,fz z,fq z)) d) * log 2)
    (cmi (push (fun z => (fu z,fv z,fq z)) d) * log 2)

lemma from_source (P : Law (Src Q U V)) (hp : ∀ t, 0 < P.p t)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : feasible r s P.p) : Good r s := by
  let d := P.pair (uniform Bit)
  have pos (z : Obs Q U V) : 0 < d.p z := mul_pos (hp _) (by
    change 0 < (Fintype.card Bit : ℝ)⁻¹
    positivity)
  let a : Q := Classical.choice (inferInstance : Nonempty Q)
  let b : U := Classical.choice (inferInstance : Nonempty U)
  let c : V := Classical.choice (inferInstance : Nonempty V)
  have hq : ∀ i, 0 < prob d fq i :=
    fun i => prob_pos _ _ _ ⟨((i,b,c,0),0),rfl,pos _⟩
  have hu : ∀ i, 0 < prob d (fun z => (fq z,fu z)) i :=
    fun i => prob_pos _ _ _ ⟨((i.1,i.2,c,0),0),rfl,pos _⟩
  have hv : ∀ i, 0 < prob d (fun z => (fq z,fv z)) i :=
    fun i => prob_pos _ _ _ ⟨((i.1,b,i.2,0),0),rfl,pos _⟩
  have ht : ∀ i, 0 < prob d (fun z => ((fq z,fu z),fv z)) i :=
    fun i => prob_pos _ _ _ ⟨((i.1.1,i.1.2,i.2,0),0),rfl,pos _⟩
  obtain ⟨L,M,hL,hM,eL,eM,ml⟩ := metric_exists d fq fu fy hq hu
    (fun i => prob_pos _ _ _ ⟨((a,b,c,i),i),inf_idem i,pos _⟩)
    (fun i => prob_pos _ _ _ ⟨((i.1.1,i.1.2,c,i.2),i.2),Prod.ext rfl (inf_idem i.2),pos _⟩)
    (fun i => prob_pos _ _ _ ⟨((i.1,b,c,i.2),i.2),Prod.ext rfl (inf_idem i.2),pos _⟩)
  obtain ⟨N,O,hN,hO,eN,eO,on'⟩ := metric_exists d fq fv fz hq hv
    (fun i => prob_pos _ _ _ ⟨((a,b,c,i),i),sup_idem i,pos _⟩)
    (fun i => prob_pos _ _ _ ⟨((i.1.1,b,i.1.2,i.2),i.2),Prod.ext rfl (sup_idem i.2),pos _⟩)
    (fun i => prob_pos _ _ _ ⟨((i.1,b,c,i.2),i.2),Prod.ext rfl (sup_idem i.2),pos _⟩)
  let q := d.map fq
  let u := vec (kernel d fq fu hq)
  let v := satV d fq fu fv fx hq ht
  let w := weight d fq fu fv
  let F : Metric q u := {
    full := fun i j => L i (j i)
    priv := fun i j => M i (j i)
    norm := by
      intro y
      refine le_trans ?_ (hL y)
      exact mono _ fun i => (coord _ i (fun j => exp (L i j y))).le
    cond := fun i y => (coord _ i (fun j => exp (M i j y))).le.trans (hM i y) }
  let G : Metric q v := {
    full := fun i j => N i (j.1 i)
    priv := fun i j => O i (j.1 i)
    norm := by
      intro y
      refine le_trans ?_ (hN y)
      apply mono
      intro i
      simp only [v,satV,pairs,const]
      exact (coord _ i (fun j => exp (N i j y))).le
    cond := by
      intro i y
      simp only [v,satV,pairs,const]
      exact (coord _ i (fun j => exp (O i j y))).le.trans (hO i y) }
  obtain ⟨hw,hw'⟩ := weight_ok d fq fu fv fx hq hu hv ht
  obtain ⟨ec,nn⟩ := ratio_mean d fq fu fv hq hu hv ht
  have tr := transfer d fq fu fv fx hq hu hv ht
  have left (l : Q → U → Bit → ℝ) :
      mean q u v w (channelScore input (fun i j => l i (j i))) =
        d.E (fun z => l (fq z) (fu z) (fy z)) := by
    refine (tr (fun i j _ x => (uniform Bit).E fun r => l i j (x ⊓ r))).trans ?_
    simp only [d,pairs,fq,fu,fy,fx,const]
  have right (l : Q → V → Bit → ℝ) :
      mean q u v w (otherScore input (fun i j => l i (j.1 i))) =
        d.E (fun z => l (fq z) (fv z) (fz z)) := by
    refine (tr (fun i _ k x => (uniform Bit).E fun r => l i k (x ⊔ r))).trans ?_
    simp only [d,pairs,fq,fv,fz,fx,const]
  have corr : mean q u v w (fun i j k _ => log (w i j k)) =
      d.E (fun z => log (ratio d fq fu fv (fq z) (fu z) (fv z))) := by
    simp only [mean,const]
    exact tr (fun i j k _ => log (ratio d fq fu fv i j k))
  have sl : slack r s (d.E fun z => L (fq z) (fu z) (fy z))
      (d.E fun z => N (fq z) (fv z) (fz z)) (d.E fun z => M (fq z) (fu z) (fy z))
      (d.E fun z => O (fq z) (fv z) (fz z))
      (d.E fun z => log (ratio d fq fu fv (fq z) (fu z) (fv z))) := by
    rw [eL,eN,eM,eO,ec]
    exact h
  obtain ⟨p⟩ := split_rates hr hs nn sl.1 sl.2.1 sl.2.2.1 sl.2.2.2
    (sl.2.2.1.imp_right fun e => e.imp_right fun h => h.trans_le (add_le_add le_rfl on'))
  rw [← left L,← right N,← left M,← right O,← corr] at p
  exact ⟨p.a,p.b,p.ha,p.ar,p.hb,p.bs,fun ε he =>
    coding q u v hw hw' input F G he p⟩

lemma contPush {A B : Type} [Fintype A] (f : A → B) (D : ℝ → A → ℝ)
    (h : Continuous D) : Continuous (fun t => push f (D t)) := by
  apply continuous_pi
  intro b
  have eq (t : ℝ) : push f (D t) b =
      ∑ a, (if f a = b then (1:ℝ) else 0) * D t a := by
    simp [push,ite_mul]
  simp_rw [eq]
  fun_prop

lemma contEnt {A : Type} [Fintype A] (D : ℝ → A → ℝ)
    (h : Continuous D) : Continuous (fun t => ent (D t)) := by
  unfold ent
  fun_prop

lemma contMI {A B : Type} [Fintype A] [Fintype B] (D : ℝ → A × B → ℝ)
    (h : Continuous D) : Continuous (fun t => mi (D t) * log 2) := by
  exact (((contEnt _ (contPush Prod.fst D h)).add
    (contEnt _ (contPush Prod.snd D h))).sub (contEnt D h)).mul continuous_const

lemma contCMI {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (D : ℝ → A × B × C → ℝ) (h : Continuous D) :
    Continuous (fun t => cmi (D t) * log 2) := by
  have hD1 : Continuous (fun t => push (fun x : A × B × C => (x.1, x.2.2)) (D t)) :=
    contPush (fun x : A × B × C => (x.1, x.2.2)) D h
  have hD2 : Continuous (fun t => push (fun x : A × B × C => (x.2.1, x.2.2)) (D t)) :=
    contPush (fun x : A × B × C => (x.2.1, x.2.2)) D h
  have hD3 : Continuous (fun t => push (fun x : A × B × C => x.2.2) (D t)) :=
    contPush (fun x : A × B × C => x.2.2) D h
  have e1 : Continuous (fun t => ent (push (fun x : A × B × C => (x.1, x.2.2)) (D t))) :=
    contEnt _ hD1
  have e2 : Continuous (fun t => ent (push (fun x : A × B × C => (x.2.1, x.2.2)) (D t))) :=
    contEnt _ hD2
  have e3 : Continuous (fun t => ent (D t)) := contEnt _ h
  have e4 : Continuous (fun t => ent (push (fun x : A × B × C => x.2.2) (D t))) :=
    contEnt _ hD3
  have cm : Continuous (fun t => cmi (D t)) := by
    unfold cmi
    exact ((e1.add e2).sub e3).sub e4
  exact cm.mul continuous_const

lemma perturb (P : Law (Src Q U V)) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : feasible r s P.p) : Good r s := by
  let m := uniform (Src Q U V)
  let F := fun (t : ℝ) z => (1-t)*P.p z + t*m.p z
  have constant (p : Prop) : IsOpen {t : ℝ | p} := by
    by_cases hp : p <;> simp [hp]
  have op : IsOpen {t | feasible r s (F t)} := by
    unfold feasible slack
    try dsimp only
    simp only [Set.ofPred_and,Set.ofPred_or]
    let D := fun (t : ℝ) (z : Obs Q U V) => F t z.1 * (Fintype.card Bit : ℝ)⁻¹
    have cd : Continuous D := by unfold D F; fun_prop
    have ca := contMI _ (contPush (fun z => ((fq z,fu z),fy z)) D cd)
    have cb := contMI _ (contPush (fun z => ((fq z,fv z),fz z)) D cd)
    have cc := contCMI _ (contPush (fun z => (fu z,fy z,fq z)) D cd)
    have ce := contCMI _ (contPush (fun z => (fv z,fz z,fq z)) D cd)
    have ci := contCMI _ (contPush (fun z => (fu z,fv z,fq z)) D cd)
    have cl : Continuous (fun _ : ℝ => r+s) := continuous_const
    have lhs := cl.add ci
    exact ((constant _).union (isOpen_lt continuous_const ca)).inter
      (((constant _).union (isOpen_lt continuous_const cb)).inter
        (((constant _).union ((constant _).union (isOpen_lt lhs (ca.add ce)))).inter
          ((constant _).union ((constant _).union (isOpen_lt lhs (cb.add cc))))))
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), feasible r s (F t) :=
    mem_nhdsWithin_of_mem_nhds (op.mem_nhds (show (0:ℝ) ∈ {t | feasible r s (F t)} by
      simpa [F] using h))
  have lt1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨t,hf,ht,lt⟩ := (ev.and ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    self_mem_nhdsWithin).and lt1)).exists
  have pos (z) : 0 < F t z := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr lt.le) (P.nn z)) (mul_pos ht (by
      change 0 < (Fintype.card (Src Q U V) : ℝ)⁻¹
      positivity))
  have one : ∑ z, F t z = 1 := by
    simp [F,sum_add_distrib,← mul_sum,mass]
  exact from_source ⟨F t,fun z => (pos z).le,one⟩ pos hr hs hf

end Source


section Bridge
variable [Fintype A] [Fintype Q] [Fintype U] [Fintype V]

omit [Fintype A] in
lemma mask_push (P : Src Q U V → ℝ) (g : Src Q U V × (Bit × Bit) → A) :
    push g (fun z => P z.1 * bssc z.1.2.2.2 z.2) =
    push (fun z : Obs Q U V => g (z.1,fy z,fz z))
      (fun z => P z.1 * (Fintype.card Bit : ℝ)⁻¹) := by
  funext a
  unfold push
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  have bit (x : Bit) (F : Bit × Bit → Prop) [DecidablePred F] :
      (∑ i, ∑ j, if F (i,j) then P t * bssc x (i,j) else 0) =
      ∑ i : Bit, if F (x ⊓ i,x ⊔ i) then P t * (Fintype.card Bit : ℝ)⁻¹ else 0 := by
    fin_cases x <;> norm_num [Bit,Fin.sum_univ_two,bssc,inf_eq_minDefault,sup_eq_maxDefault,
      min_def,max_def,Fin.reduceFinMk,div_eq_mul_inv]
  rw [Fintype.sum_prod_type]
  exact bit t.2.2.2 (fun y => g (t,y) = a)

lemma drop_mask (P : Src Q U V → ℝ) :
    push (fun z : Obs Q U V => (fu z,fv z,fq z))
      (fun z => P z.1 * (Fintype.card Bit : ℝ)⁻¹) =
    push (fun t => (t.2.1,t.2.2.1,t.1)) P := by
  funext a
  unfold push
  conv_lhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  simp only [fu, fv, fq]
  by_cases h : (t.2.1, t.2.2.1, t.1) = a
  · simp only [if_pos h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num [Bit]
    ring
  · simp [if_neg h]

lemma operational {p : ℝ × ℝ} (hp : p ∈ martonInnerBound bssc)
    (δ : ℝ) (hd : 0 < δ) :
    Good (max 0 (p.1-δ/2) * log 2) (max 0 (p.2-δ/2) * log 2) := by
  obtain ⟨z,hz,dist⟩ := _root_.Metric.mem_closure_iff.mp hp (δ/2) (half_pos hd)
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at dist
  obtain ⟨hx,hy,k,i,j,P,hP,h1,H⟩ := hz
  have ne : Nonempty (Src (Fin k) (Fin i) (Fin j)) := by
    by_contra h
    let : IsEmpty (Src (Fin k) (Fin i) (Fin j)) := not_nonempty_iff.mp h
    have hzero : (∑ z, P z) = 0 := sum_eq_zero fun z _ => isEmptyElim z
    linarith
  obtain ⟨a,b,c,d⟩ := ne
  let : Nonempty (Fin k) := ⟨a⟩
  let : Nonempty (Fin i) := ⟨b⟩
  let : Nonempty (Fin j) := ⟨c⟩
  have l : 0 < log 2 := Real.log_pos (by norm_num)
  have fst : max 0 (p.1-δ/2) * log 2 = 0 ∨ max 0 (p.1-δ/2) * log 2 < z.1 * log 2 := by
    rcases max_choice 0 (p.1-δ/2) with e|e
    · exact Or.inl (by rw [e,zero_mul])
    exact Or.inr (mul_lt_mul_of_pos_right (by linarith [(abs_lt.mp dist.1).2]) l)
  have snd : max 0 (p.2-δ/2) * log 2 = 0 ∨ max 0 (p.2-δ/2) * log 2 < z.2 * log 2 := by
    rcases max_choice 0 (p.2-δ/2) with e|e
    · exact Or.inl (by rw [e,zero_mul])
    exact Or.inr (mul_lt_mul_of_pos_right (by linarith [(abs_lt.mp dist.2).2]) l)
  apply perturb (Q := Fin k) (U := Fin i) (V := Fin j) ⟨P,hP,h1⟩
    (mul_nonneg (le_max_left _ _) l.le) (mul_nonneg (le_max_left _ _) l.le)
  try dsimp only at H
  rw [mask_push,mask_push,mask_push,mask_push] at H
  unfold feasible
  try dsimp only
  rw [drop_mask]
  simp only [fu,fv,fq]
  refine ⟨fst.imp_right fun h => h.trans_le (mul_le_mul_of_nonneg_right H.1 l.le),
    snd.imp_right fun h => h.trans_le (mul_le_mul_of_nonneg_right H.2.1 l.le),
    fst.imp_right fun h => snd.imp_right fun g => ?_,
    fst.imp_right fun h => snd.imp_right fun g => ?_⟩
  · linarith only [h,g,mul_le_mul_of_nonneg_right H.2.2.1 l.le]
  linarith only [h,g,mul_le_mul_of_nonneg_right H.2.2.2 l.le]

end Bridge

section Padding
variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def stepWord (n : ℕ) : Bit × Word n Bit ≃ Word (n+1) Bit where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0,fun i => w i.succ)
  left_inv p := by simp
  right_inv w := by funext i; cases i using Fin.cases <;> simp

lemma head_avg {n : ℕ} (f : Word (n+1) Bit → ℝ) :
    (𝔼 r, f r) = 𝔼 a : Bit, 𝔼 r : Word n Bit, f (Fin.cons a r) := by
  rw [← Fintype.expect_equiv (stepWord n) (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl),
    avg_prod]

def bonus (b i y : Bit) : ℝ :=
  if y = b then if i = b then log (3/2) else log (1/2) else 0

lemma bonus_norm (b y : Bit) : (𝔼 i, exp (bonus b i y)) ≤ 1 := by
  fin_cases b <;> fin_cases y <;>
    norm_num [bonus,expect_eq_sum_div_card,Bit,Fin.sum_univ_two,
      Real.exp_log (by norm_num : (0:ℝ) < 3/2),Real.exp_log (by norm_num : (0:ℝ) < 1/2),
      Fin.reduceFinMk]

def gain := log (3/2) / 4

lemma gain_pos : 0 < gain := div_pos (Real.log_pos (by norm_num)) (by norm_num)

lemma gain_inf : (𝔼 i, 𝔼 r, bonus 1 i (i ⊓ r)) = gain := by
  norm_num [bonus,expect_eq_sum_div_card,Bit,Fin.sum_univ_two,inf_eq_minDefault,min_def,
    Fin.reduceFinMk,gain]
  ring

lemma gain_sup : (𝔼 i, 𝔼 r, bonus 0 i (i ⊔ r)) = gain := by
  norm_num [bonus,expect_eq_sum_div_card,Bit,Fin.sum_univ_two,sup_eq_maxDefault,max_def,
    Fin.reduceFinMk,gain]
  ring

def target (R S : ℝ) :=
  ∃ n m l : ℕ, 0 < n ∧ 0 < m ∧ 0 < l ∧
  ∃ x : Fin m → Fin l → Word n Bit,
    let P := fun i y => 𝔼 j, 𝔼 z, if x i j ⊓ z = y then (1:ℝ) else 0
    let Q := fun j y => 𝔼 i, 𝔼 z, if x i j ⊔ z = y then (1:ℝ) else 0
    let I := fun {k : ℕ} (p : Fin k → Word n Bit → ℝ) =>
      ∑ y, (negMulLog (𝔼 i, p i y) - 𝔼 i, negMulLog (p i y))
    n*R < I P ∧ n*S < I Q

lemma relabel {n : ℕ} (hn : 0 < n) (x : A → B → Word n Bit)
    (L : A → Word n Bit → ℝ) (K : B → Word n Bit → ℝ)
    (hL : ∀ y, (𝔼 i, exp (L i y)) ≤ 1) (hK : ∀ y, (𝔼 i, exp (K i y)) ≤ 1)
    {R S : ℝ}
    (h : n*R < 𝔼 i, 𝔼 j, 𝔼 z, L i (x i j ⊓ z))
    (k : n*S < 𝔼 j, 𝔼 i, 𝔼 z, K j (x i j ⊔ z)) : target R S := by
  let a := (Fintype.equivFin A).symm
  let b := (Fintype.equivFin B).symm
  let : Nonempty (Fin (Fintype.card A)) := ⟨a.symm (Classical.choice (inferInstance : Nonempty A))⟩
  let : Nonempty (Fin (Fintype.card B)) := ⟨b.symm (Classical.choice (inferInstance : Nonempty B))⟩
  refine ⟨n,_,_,hn,Fintype.card_pos,Fintype.card_pos,fun i j => x (a i) (b j),?_,?_⟩
  · refine lt_of_lt_of_le ?_ ((finite_law (fun i j z => x (a i) (b j) ⊓ z)).1
      (fun i => L (a i)) (fun y =>
        (Fintype.expect_equiv a _ (fun i => exp (L i y)) (fun _ => rfl)).le.trans (hL y)))
    rw [Fintype.expect_equiv a _ (fun i => 𝔼 j, 𝔼 z, L i (x i (b j) ⊓ z)) (fun _ => rfl)]
    simpa only [show ∀ i, (𝔼 j, 𝔼 z, L i (x i (b j) ⊓ z)) =
      𝔼 j, 𝔼 z, L i (x i j ⊓ z) from fun i => Fintype.expect_equiv b _ _ (fun _ => rfl)] using h
  refine lt_of_lt_of_le ?_ ((finite_law (fun j i z => x (a i) (b j) ⊔ z)).1
    (fun j => K (b j)) (fun y =>
      (Fintype.expect_equiv b _ (fun j => exp (K j y)) (fun _ => rfl)).le.trans (hK y)))
  rw [Fintype.expect_equiv b _ (fun j => 𝔼 i, 𝔼 z, K j (x (a i) j ⊔ z)) (fun _ => rfl)]
  simpa only [show ∀ j, (𝔼 i, 𝔼 z, K j (x (a i) j ⊔ z)) =
    𝔼 i, 𝔼 z, K j (x i j ⊔ z) from fun j => Fintype.expect_equiv a _ _ (fun _ => rfl)] using k


lemma padding {n : ℕ} (x : A → B → Word n Bit)
    (L : A → Word n Bit → ℝ) (K : B → Word n Bit → ℝ)
    (hL : ∀ y, (𝔼 i, exp (L i y)) ≤ 1) (hK : ∀ y, (𝔼 i, exp (K i y)) ≤ 1)
    {R S : ℝ}
    (h : (↑(n+2 : ℕ):ℝ)*R < gain + 𝔼 i, 𝔼 j, 𝔼 z, L i (x i j ⊓ z))
    (k : (↑(n+2 : ℕ):ℝ)*S < gain + 𝔼 j, 𝔼 i, 𝔼 z, K j (x i j ⊔ z)) : target R S := by
  let t := fun (w : Word (n+2) Bit) (i : Fin n) => w i.succ.succ
  let enc := fun (i : Bit × A) (j : Bit × B) =>
    (stepWord (n+1)) (i.1,stepWord n (j.1,x i.2 j.2))
  apply relabel (Nat.succ_pos _) enc
    (fun i w => bonus 1 i.1 (w 0) + L i.2 (t w))
    (fun j w => bonus 0 j.1 (w (Fin.succ (0 : Fin (n+1)))) + K j.2 (t w))
  · intro y
    rw [avg_prod]
    simp only [exp_add,← mul_expect,← expect_mul]
    exact mul_le_one₀ (bonus_norm _ _) (expect_nonneg fun _ _ => (exp_pos _).le) (hL _)
  · intro y
    rw [avg_prod]
    simp only [exp_add,← mul_expect,← expect_mul]
    exact mul_le_one₀ (bonus_norm _ _) (expect_nonneg fun _ _ => (exp_pos _).le) (hK _)
  · have eq (a b : Bit) (i : A) (j : B) (u v : Bit) (z : Word n Bit) :
        t (enc (a,i) (b,j) ⊓ Fin.cons u (Fin.cons v z)) = x i j ⊓ z := by
      funext m
      simp [t,enc,stepWord]
    simp only [avg_prod,head_avg (n := n+1),head_avg (n := n),eq,
      expect_add_distrib,Fintype.expect_const]
    simpa only [enc,stepWord,Equiv.coe_fn_mk,Pi.inf_apply,Fin.cons_zero,
      Fintype.expect_const,gain_inf] using h
  have eq (a b : Bit) (i : A) (j : B) (u v : Bit) (z : Word n Bit) :
      t (enc (a,i) (b,j) ⊔ Fin.cons u (Fin.cons v z)) = x i j ⊔ z := by
    funext m
    simp [t,enc,stepWord]
  simp only [avg_prod,head_avg (n := n+1),head_avg (n := n),eq,
    expect_add_distrib,Fintype.expect_const]
  simpa only [enc,stepWord,Equiv.coe_fn_mk,Pi.sup_apply,Fin.cons_succ,Fin.cons_zero,
    Fintype.expect_const,gain_sup] using k

def margin (r R ε : ℝ) (n : ℕ) :=
  r = 0 ∧ R = 0 ∨ (↑(n+2 : ℕ):ℝ)*R < n*r - 3*log 2 - n*r*(23*ε)

lemma decode_score {n : ℕ} (x : A → B → Word n Bit)
    (op : Word n Bit → Word n Bit → Word n Bit) (d : Word n Bit → A)
    {r R ε : ℝ} (hr : 0 ≤ r) (hm : margin r R ε n)
    (hs : n*r - 2*log 2 ≤ log (Fintype.card A))
    (he : (𝔼 i, 𝔼 j, 𝔼 z, err (d (op (x i j) z)) i) < 23*ε) :
    ∃ L : A → Word n Bit → ℝ, (∀ y, (𝔼 i, exp (L i y)) ≤ 1) ∧
      (↑(n+2 : ℕ):ℝ)*R < gain + 𝔼 i, 𝔼 j, 𝔼 z, L i (op (x i j) z) := by
  rcases hm with ⟨_,e⟩|hm
  · exact ⟨fun _ _ => 0,by simp,by simp [e,gain_pos]⟩
  let m : ℝ := Fintype.card A
  have hp : 0 < m := by unfold m; positivity
  let L := fun i y => (if d y = i then log m else 0) - log 2
  refine ⟨L,?_,?_⟩
  · intro y
    rw [expect_eq_sum_div_card,card_univ,div_le_iff₀ hp]
    calc
      _ ≤ ∑ i, ((if d y = i then m else 0) + 1) / 2 := by
        refine sum_le_sum fun i _ => ?_
        unfold L
        rw [exp_sub,exp_log (by norm_num : (0:ℝ)<2)]
        split
        all_goals simp [exp_log hp]
        all_goals linarith
      _ = _ := by rw [← Finset.sum_div,sum_add_distrib]; simp [m]
  have cell (i y) : n*r - 3*log 2 - n*r*err (d y) i ≤ L i y := by
    unfold L err m
    split <;> linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have hh := expect_le_expect (s := univ) fun i _ =>
    expect_le_expect (s := univ) fun j _ =>
      expect_le_expect (s := univ) fun z _ => cell i (op (x i j) z)
  simp only [expect_sub_distrib,Fintype.expect_const,← mul_expect] at hh
  linarith only [hh,hm,gain_pos,mul_le_mul_of_nonneg_left he.le
    (show 0 ≤ (n:ℝ)*r by positivity)]

end Padding

lemma eventual_margin {r R : ℝ} (h : r = 0 ∧ R = 0 ∨ R < r) (hr : 0 ≤ r) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η → ∀ᶠ n in atTop, margin r R ε n := by
  rcases h with h|h
  · exact ⟨1,zero_lt_one,fun _ _ _ => Eventually.of_forall fun _ => Or.inl h⟩
  refine ⟨(r-R)/(23*r+1),by have := sub_pos.mpr h; positivity,?_⟩
  intro ε he hk
  rw [le_div_iff₀ (by positivity)] at hk
  have hp : 0 < r-R-r*(23*ε) := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*R+3*log 2)/(r-R-r*(23*ε)))
  filter_upwards [eventually_ge_atTop N] with n hn
  right
  have h' := (div_lt_iff₀ hp).mp (hN.trans_le (Nat.cast_le.mpr hn))
  push_cast
  linarith only [h']

lemma size_msg {r a : ℝ} (ha : 0 ≤ a) (ar : a ≤ r) (n : ℕ) :
    n*r - 2*log 2 ≤ log (Fintype.card (Msg n r a)) := by
  have hp (x : ℝ) : 0 < (countAt n x : ℝ) := by
    exact_mod_cast (show 0 < countAt n x from le_max_left 1 _)
  simp only [Msg,Idx,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    log_mul (hp a).ne' (hp (r-a)).ne']
  linarith [(count_bounds ha n).2,(count_bounds (sub_nonneg.mpr ar) n).2]

lemma finish {r s R S : ℝ} (h : Good r s)
    (hR : r = 0 ∧ R = 0 ∨ R < r) (hS : s = 0 ∧ S = 0 ∨ S < s) : target R S := by
  obtain ⟨a,b,ha,ar,hb,bs,h⟩ := h
  obtain ⟨η,hη,u⟩ := eventual_margin hR (ha.trans ar)
  obtain ⟨θ,hθ,v⟩ := eventual_margin hS (hb.trans bs)
  have he := lt_min hη hθ
  obtain ⟨n,⟨enc,d,e,hc⟩,hn,hm⟩ := ((h _ he).and ((u _ he (min_le_left _ _)).and
    (v _ he (min_le_right _ _)))).exists
  simp only [expect_add_distrib] at hc
  have nn (f : Msg n r a → Msg n s b → Word n Bit → ℝ)
      (hf : ∀ i j z, 0 ≤ f i j z) : 0 ≤ 𝔼 i, 𝔼 j, 𝔼 z, f i j z :=
    expect_nonneg fun i _ => expect_nonneg fun j _ => expect_nonneg fun z _ => hf i j z
  obtain ⟨L,hL,hl⟩ := decode_score enc (· ⊓ ·) d (ha.trans ar) hn (size_msg ha ar n)
    (lt_of_le_of_lt (le_add_of_nonneg_right (nn _ fun i j z =>
      (err_range (e (enc i j ⊔ z)) j).1)) hc)
  have k := lt_of_le_of_lt (le_add_of_nonneg_left (nn (fun i j z =>
    err (d (enc i j ⊓ z)) i) fun _ _ _ => (err_range _ _).1)) hc
  rw [expect_comm] at k
  obtain ⟨K,hK,hk⟩ := decode_score (fun j i => enc i j) (· ⊔ ·) e (hb.trans bs)
    hm (size_msg hb bs n) k
  exact padding enc L K hL hK hl hk

lemma shrink (x δ : ℝ) (hd : 0 < δ) :
    max 0 (x-δ/2)*log 2 = 0 ∧ max 0 (x-δ)*log 2 = 0 ∨
    max 0 (x-δ)*log 2 < max 0 (x-δ/2)*log 2 := by
  by_cases h : x ≤ δ/2
  · left
    rw [max_eq_left (by linarith : x-δ/2 ≤ 0),max_eq_left (by linarith : x-δ ≤ 0)]
    simp
  right
  apply mul_lt_mul_of_pos_right _ (Real.log_pos (by norm_num))
  rw [max_eq_right (by linarith : 0 ≤ x-δ/2)]
  exact max_lt (by linarith) (by linarith)

end MartonArray
end

theorem OMA.solution : OMA.R_binary_skew_symmetric_broadcast_channel_capacity_R1.H3 := by
  intro p hp δ hd
  have h := MartonArray.finish (MartonArray.operational hp δ hd)
    (MartonArray.shrink p.1 δ hd) (MartonArray.shrink p.2 δ hd)
  unfold MartonArray.target at h
  simpa only [mul_assoc] using h
