import OMAStatements.S_mo_280126

namespace BrownPower
variable {I D : Type} [Group D]

def slice (B : Subgroup (I → D)) (S : Set I) (i : I) : Subgroup D where
  carrier := {x | ∃ f ∈ B, f i = x ∧ ∀ j ∈ S, f j = 1}
  one_mem' := ⟨1, B.one_mem, rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl,h⟩ ⟨g,hg,rfl,h'⟩
    exact ⟨f*g,B.mul_mem hf hg,rfl,fun j hj => by simp [Pi.mul_apply,h j hj,h' j hj]⟩
  inv_mem' := by
    rintro _ ⟨f,hf,rfl,h⟩
    exact ⟨f⁻¹,B.inv_mem hf,rfl,fun j hj => by simp [h j hj]⟩

lemma slice_normal (B : Subgroup (I → D)) (hB : ∀ d : D, (fun _ => d) ∈ B)
    (S : Set I) (i : I) : (slice B S i).Normal := by
  constructor
  rintro _ ⟨f,hf,rfl,h⟩ g
  exact ⟨(fun _ => g) * f * (fun _ => g)⁻¹,B.mul_mem (B.mul_mem (hB g) hf) (B.inv_mem (hB g)),rfl,fun j hj => by simp [h j hj]⟩

lemma slice_insert [IsSimpleGroup D] (hn : ∃ x y : D, x*y ≠ y*x)
    (B : Subgroup (I → D)) (hB : ∀ d : D, (fun _ => d) ∈ B)
    (S : Set I) (i j : I) (ha : slice B S i = ⊤) (hb : slice B {j} i = ⊤) :
    slice B (insert j S) i = ⊤ := by
  apply (@Subgroup.Normal.eq_bot_or_eq_top D _ _ _ (slice_normal B hB (insert j S) i)).resolve_left
  intro he
  obtain ⟨x,y,hxy⟩ := hn
  have hx : x ∈ slice B S i := ha ▸ Subgroup.mem_top _
  have hy : y ∈ slice B {j} i := hb ▸ Subgroup.mem_top _
  obtain ⟨f,hf,rfl,hfS⟩ := hx
  obtain ⟨g,hg,rfl,hgj⟩ := hy
  have hm : f i * g i * (f i)⁻¹ * (g i)⁻¹ ∈ slice B (insert j S) i := by
    refine ⟨f*g*f⁻¹*g⁻¹,B.mul_mem (B.mul_mem (B.mul_mem hf hg) (B.inv_mem hf)) (B.inv_mem hg),rfl,?_⟩
    rintro k (rfl | hk)
    · simp [hgj _ (Set.mem_singleton _)]
    · simp [hfS k hk]
  rw [he,Subgroup.mem_bot,mul_inv_eq_one] at hm
  exact hxy ((mul_inv_eq_iff_eq_mul).mp hm)

lemma slice_all [IsSimpleGroup D] (B : Subgroup (I → D)) (hn : ∃ x y : D, x*y ≠ y*x)
    (hB : ∀ d : D, (fun _ => d) ∈ B) (S : Finset I) (i : I)
    (hS : ∀ j ∈ S, ∃ f ∈ B, f i ≠ f j) : slice B S i = ⊤ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    apply top_unique
    intro x _
    exact ⟨_,hB x,rfl,by simp⟩
  | @insert j S hj ih =>
    rw [Finset.coe_insert]
    apply slice_insert hn B hB _ _ _ (ih (fun j hj => hS _ (Finset.mem_insert_of_mem hj)))
    apply (@Subgroup.Normal.eq_bot_or_eq_top D _ _ _ (slice_normal B hB {j} i)).resolve_left
    intro hb
    obtain ⟨f,hf,hnf⟩ := hS j (Finset.mem_insert_self _ _)
    have hm : f i * (f j)⁻¹ ∈ slice B {j} i :=
      ⟨f * (fun _ => f j)⁻¹,B.mul_mem hf (B.inv_mem (hB (f j))),rfl,by simp⟩
    rw [hb,Subgroup.mem_bot,mul_inv_eq_one] at hm
    exact hnf hm

lemma determined [IsSimpleGroup D] [Fintype I] (hn : ∃ x y : D, x*y ≠ y*x) (B : Subgroup (I → D))
    (hB : ∀ d : D, (fun _ => d) ∈ B)
    (u : I → D) (hu : ∀ i j, (∀ f ∈ B, f i = f j) → u i = u j) : u ∈ B := by
  classical
  let build (S : Finset I) := ∃ f ∈ B, ∀ i ∈ S, f i = u i
  have aux (S : Finset I) : build S := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,B.one_mem,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨f,hf,hfS⟩ := ih
      let T := S.filter fun j => ∃ g ∈ B, g i ≠ g j
      have ht := slice_all B hn hB T i (fun j hj => (Finset.mem_filter.mp hj).2)
      have hx : u i * (f i)⁻¹ ∈ slice B T i := ht ▸ Subgroup.mem_top _
      obtain ⟨g,hg,hgi,hgT⟩ := hx
      refine ⟨g*f,B.mul_mem hg hf,?_⟩
      intro j hj
      by_cases he : ∀ g ∈ B, g i = g j
      · change g j * f j = u j
        rw [← he _ hg,← he _ hf, ← hu _ _ he, hgi]
        simp
      · push_neg at he
        have hj' : j ∈ S := (Finset.mem_insert.mp hj).resolve_left (by rintro rfl; simp at he)
        have htj : j ∈ T := Finset.mem_filter.mpr ⟨hj',he⟩
        simp [Pi.mul_apply,hgT j htj,hfS j hj']
  obtain ⟨f,hf,he⟩ := aux Finset.univ
  rwa [show u = f from funext fun i => (he i (Finset.mem_univ _)).symm]

variable {P : Type} [Group P]

def block (D : Type) [Group D] (L : Subgroup P) : Subgroup (RegularWreathProduct D P) where
  carrier := {w | ∀ x : P, ∀ y ∈ L, w.left (x*y) = w.left x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x y hy
    change a.left (x*y) * b.left (a.right⁻¹ * (x*y)) = a.left x * b.left (a.right⁻¹*x)
    rw [ha _ _ hy,← mul_assoc, hb _ _ hy]
  inv_mem' := by
    intro a ha x y hy
    change (a.left (a.right * (x*y)))⁻¹ = (a.left (a.right*x))⁻¹
    rw [← mul_assoc,ha _ _ hy]

lemma block_le [Nontrivial D] (L M : Subgroup P) : block D M ≤ block D L ↔ L ≤ M := by
  classical
  refine ⟨fun hle => ?_,fun hle _ hw x y hy => hw x y (hle hy)⟩
  obtain ⟨d,hd⟩ := exists_ne (1 : D)
  let f : RegularWreathProduct D P := ⟨fun x => if x ∈ M then d else 1,1⟩
  have hf : f ∈ block D M := by
    intro x y hy
    simp [f,Subgroup.mul_mem_cancel_right M hy]
  intro y hy
  have he := hle hf 1 y hy
  by_contra h
  simpa [f,h,hd.symm] using he

lemma block_bot : block D (⊥ : Subgroup P) = ⊤ := by
  apply top_unique
  intro w _ x y hy
  simp [Subgroup.mem_bot.mp hy]

def colors (B : Subgroup (RegularWreathProduct D P)) : Subgroup P where
  carrier := {y | ∀ w ∈ B, ∀ x : P, w.left (x*y) = w.left x}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb w hw x; rw [← mul_assoc, hb _ hw,ha _ hw]
  inv_mem' := by intro a ha w hw x; simpa using (ha w hw (x*a⁻¹)).symm

lemma block_classification [Fintype P] [IsSimpleGroup D] (hn : ∃ x y : D, x*y ≠ y*x)
    (B : Subgroup (RegularWreathProduct D P)) (hB : block D ⊤ ≤ B) : block D (colors B) = B := by
  refine le_antisymm ?_ (fun w hw x y hy => hy w hw x)
  let shift (p : P) : RegularWreathProduct D P := ⟨1,p⟩
  have hs (p : P) : shift p ∈ B := hB (by intro x y hy; rfl)
  let base : (P → D) →* RegularWreathProduct D P :=
    { toFun := fun f => ⟨f,1⟩, map_one' := rfl, map_mul' := fun f g => by ext x <;> simp }
  let C := B.comap base
  have hc (d : D) : (fun _ => d) ∈ C := hB (by intro x y hy; rfl)
  intro w hw
  have hco (i j : P) (he : ∀ f ∈ C, f i = f j) : i⁻¹*j ∈ colors B := by
    intro v hv x
    let p := x * i⁻¹
    let u : RegularWreathProduct D P := shift p⁻¹ * v
    have hu : u ∈ B := B.mul_mem (hs _) hv
    have hu' : u.left ∈ C := by
      change base u.left ∈ B
      have hx : base u.left = u * shift u.right⁻¹ := by ext k <;> simp [base,shift]
      rw [hx]; exact B.mul_mem hu (hs _)
    have e := he u.left hu'
    simpa [u,shift,p,mul_assoc] using e.symm
  have hw' : w.left ∈ C := determined hn C hc _ fun i j he => by
    have eqn := hw i (i⁻¹*j) (hco i j he)
    simpa using eqn.symm
  have hx : w = base w.left * shift w.right := by ext k <;> simp [base,shift]
  rw [hx]; exact B.mul_mem hw' (hs _)

abbrev pairRep (a : P) : Representation ℂ (RegularWreathProduct D P) (P → D → ℂ) where
  toFun w :=
    { toFun := fun f x t => f (w.right⁻¹*x) ((w.left x)⁻¹*t*w.left (x*a))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x t; simp
  map_mul' w v := by ext f x t; simp [mul_assoc]

def big (P D : Type) [Group P] [Group D] : Submodule ℂ (P → D → ℂ) where
  carrier := {f | ∀ x y d t, f x t = f y (d⁻¹*t*d)}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x y d t; simp [hf x y d t,hg x y d t]
  smul_mem' := by intro c f hf x y d t; simp [hf x y d t]

def small (P D : Type) [Group P] [Group D] : Submodule ℂ (P → D → ℂ) where
  carrier := {f | ∀ x y t u, f x t = f y u}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x y t u; simp [hf x y t u,hg x y t u]
  smul_mem' := by intro c f hf x y t u; simp [hf x y t u]

lemma small_lt [Nontrivial D] : small P D < big P D := by
  classical
  constructor
  · intro f hf x y d t; exact hf x y _ _
  · intro h
    let f : P → D → ℂ := fun _ t => if t = 1 then 1 else 0
    have hb : f ∈ big P D := by intro x y d t; simp [f,mul_assoc,inv_mul_eq_one]
    obtain ⟨t,ht⟩ := exists_ne (1 : D)
    have e := h hb (1:P) 1 1 t
    simpa [f,ht] using e

lemma pairFix (a : P) (L : Subgroup P) [Decidable (a ∈ L)] :
    Representation.invariants ((pairRep (D := D) a).comp (block D L).subtype) =
    if a ∈ L then big P D else small P D := by
  classical
  ext f
  have eval (hf : f ∈ Representation.invariants ((pairRep (D := D) a).comp (block D L).subtype))
      (w : RegularWreathProduct D P) (hw : w ∈ block D L) (x : P) (t : D) :
      f (w.right⁻¹*x) ((w.left x)⁻¹*t*w.left (x*a)) = f x t :=
    congrFun (congrFun (hf ⟨w,hw⟩) x) t
  split_ifs with ha
  · constructor
    · intro hf x y d t
      simpa [mul_assoc] using (eval hf ⟨fun _ => d, x*y⁻¹⟩ (by intro _ _ _; rfl) x t).symm
    · intro hf w
      funext x t
      change f (w.val.right⁻¹*x) ((w.val.left x)⁻¹*t*w.val.left (x*a)) = f x t
      rw [w.property x a ha]
      exact (hf _ _ _ _).symm
  · constructor
    · intro hf x y t u
      let b : P → D := fun p => if x⁻¹*p ∈ L then 1 else t⁻¹*u
      have hb : (⟨b,x*y⁻¹⟩ : RegularWreathProduct D P) ∈ block D L := by
        intro p q hq; simp [b,← mul_assoc,Subgroup.mul_mem_cancel_right L hq]
      simpa [b,ha,mul_assoc] using (eval hf ⟨b,x*y⁻¹⟩ hb x t).symm
    · intro hf w; funext x t; exact hf _ _ _ _
end BrownPower

namespace MaskTest

def P := Fin 32
instance : Fintype P := inferInstanceAs (Fintype (Fin 32))
instance : DecidableEq P := inferInstanceAs (DecidableEq (Fin 32))
def op (x y : P) : P := ⟨((x.val ^^^ y.val ^^^ (if 16 ≤ x.val then (y.val &&& 3) * 4 else 0)) % 32), by omega⟩
def iv (x : P) : P := op x ⟨(if 16 ≤ x.val then (x.val &&& 3)*4 else 0)%32,by omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
instance : Group P where
  mul := op
  one := ⟨0,by decide⟩
  inv := iv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

def aa : P := ⟨1,by decide⟩
def bb : P := ⟨16,by decide⟩
def xs (n : Nat) : List Nat := (List.range 32).filter (fun j => n.testBit j)
def glue (m x : Nat) : Nat := (xs m).foldl (fun s j => s ||| 2^(op ⟨x%32,by omega⟩ ⟨j%32,by omega⟩).val) m
def rows : Nat → List Nat
  | 0 => [1]
  | i+1 => let s := rows i; s ++ (s.flatMap (fun m => ((List.range (2^i)).map (fun y => glue m (2^i+y))))).eraseDups

def weight (m : Nat) : Int :=
  if (xs m).all (fun i => (op ⟨i%32,by omega⟩ ⟨i%32,by omega⟩).val == 0) then
    match (xs m).length with
    | 1 => 1 | 2 => -1 | 4 => 2 | 8 => -8 | 16 => 64 | _ => 0
  else 0

def closed (m : Nat) : Bool := (xs m).all (fun i => (xs m).all (fun j => m.testBit (op ⟨i%32,by omega⟩ ⟨j%32,by omega⟩).val))
def table := (rows 5).filter closed
abbrev J := {m // m ∈ table.toFinset}
def has (m : Nat) (x : P) := m.testBit x.val = true
instance (m : Nat) (x : P) : Decidable (has m x) := inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma validation : (∀ i : J, has i 1 ∧ (∀ x y : P, has i x → has i y → has i (x*y)) ∧ ∀ x : P, has i x → has i x⁻¹) ∧
    (∀ i j : J, (i.val &&& j.val = i.val) ↔ (∀ x : P, has i x → has j x)) ∧
    (∀ i : J, ((∀ x : P, has i x → x = 1) ↔ i.val = 1)) ∧
    (∀ i : J, (∑ j : J, if j.val &&& i.val = j.val then weight j.val else 0) = (if i.val = 1 then 1 else 0)) ∧
    ((∑ j : J, if has j aa then weight j.val else 0) = 21) ∧
    ((∑ j : J, if has j bb then weight j.val else 0) = -3) ∧ (∑ j : J, weight j.val) = 0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma glueSpec : ∀ i : Fin 5, ∀ m ∈ rows i, ∀ x : P, 2^i.val ≤ x.val → x.val < 2^(i.val+1) →
    glue m x.val ∈ rows (i.val+1) ∧ ∀ y : P, has (glue m x.val) y ↔
    has m y ∨ has m (x⁻¹*y) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma tests : (∀ i : Fin 5, ∀ x y : P, 2^i.val ≤ x.val → x.val < 2^(i.val+1) →
      ((2^i.val ≤ y.val ∧ y.val < 2^(i.val+1)) ↔ (x⁻¹*y).val < 2^i.val)) ∧
   (∀ m ∈ rows 5, (∀ x y : P, has m x → has m y → has m (x*y)) → m ∈ table) := by decide

def sg (j : J) : Subgroup P where
  carrier := {x | has j x}
  one_mem' := (validation.1 j).1
  mul_mem' := (validation.1 j).2.1 _ _
  inv_mem' := (validation.1 j).2.2 _

lemma complete (K : Subgroup P) : ∃ j, sg j = K := by
  have aux (i : ℕ) (hi : i ≤ 5) : ∃ m ∈ rows i, ∀ y : P, has m y ↔ y ∈ K ∧ y.val < 2^i := by
    induction i with
    | zero =>
      refine ⟨1,by simp [rows],fun y => ?_⟩
      have h : ∀ y : P, has 1 y ↔ y = 1 := by decide
      have h' : ∀ y : P, y.val < 2^0 ↔ y = 1 := by decide
      rw [h,h']; simp +contextual
    | succ i ih =>
      obtain ⟨m,hm,he⟩ := ih (by omega)
      by_cases hx : ∃ x ∈ K, 2^i ≤ x.val ∧ x.val < 2^(i+1)
      · obtain ⟨x,hx,lx,ux⟩ := hx
        obtain ⟨hw,hs⟩ := glueSpec ⟨i,by omega⟩ m hm x lx ux
        refine ⟨_,hw,fun y => ?_⟩
        rw [hs, he, he, ← tests.1 ⟨i,by omega⟩ x y lx ux, K.mul_mem_cancel_left (K.inv_mem hx)]
        change (y ∈ K ∧ y.val < 2^i ∨ y ∈ K ∧ 2^i ≤ y.val ∧ y.val < 2^(i+1)) ↔ _
        have hh : 2^i ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
        by_cases hy : y ∈ K <;> simp only [hy,true_and,false_and,or_self,iff_self] <;> omega
      · refine ⟨m,List.mem_append_left _ hm,fun y => ?_⟩
        rw [he]; by_cases hy : y ∈ K <;> simp [hy]
        push_neg at hx
        have hn := hx y hy
        have hh : 2^i ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
  obtain ⟨m,hm,he⟩ := aux 5 le_rfl
  have hp (x : P) : has m x ↔ x ∈ K := by simpa [show x.val < 32 from x.isLt] using he x
  have ht := tests.2 m hm (fun x y hx hy => (hp _).mpr (K.mul_mem ((hp _).mp hx) ((hp _).mp hy)))
  exact ⟨⟨m,List.mem_toFinset.mpr ht⟩,SetLike.ext fun x => hp x⟩

lemma sg_le (i j : J) : sg i ≤ sg j ↔ i.val &&& j.val = i.val := (validation.2.1 i j).symm
lemma sg_bot (i : J) : sg i = ⊥ ↔ i.val = 1 := by
  rw [← validation.2.2.1 i]
  constructor
  · intro h x hx; exact Subgroup.mem_bot.mp (h.le hx)
  · intro h; exact bot_unique fun x hx => Subgroup.mem_bot.mpr (h x hx)
lemma sg_inj : Function.Injective sg := by
  intro i j h
  have h1 := (sg_le i j).mp h.le
  have h2 := (sg_le j i).mp h.ge
  exact Subtype.ext (h1.symm.trans ((Nat.and_comm ..).trans h2))
end MaskTest

open OMA.S_mo_280126 Representation Finset
namespace BrownPower
lemma reindex {α J : Type} [Fintype α] [Fintype J] (b : J → α) (hinj : Function.Injective b)
    (p : α → Prop) [DecidablePred p] [DecidablePred (fun j => p (b j))]
    (hc : ∀ x, p x → x ∈ Set.range b) (f : α → ℤ) :
    ∑ x with p x, f x = ∑ j with p (b j), f (b j) := by
  symm
  apply Finset.sum_bij (fun j _ => b j)
  · simp
  · exact fun i _ j _ he => hinj he
  · intro x hx; obtain ⟨j,rfl⟩ := hc x (Finset.mem_filter.mp hx).2
    exact ⟨j,by simpa using hx,rfl⟩
  · simp
lemma unique_weights {J : Type} [Fintype J] {α : Type} [PartialOrder α] (b : J → α)
    (hi : Function.Injective b) (q r : J → ℤ) [DecidableLE α]
    (h : ∀ i, ∑ j with b i ≤ b j, q j = ∑ j with b i ≤ b j, r j) : q = r := by
  classical
  funext i
  induction h' : (Finset.univ.filter (fun j => b i ≤ b j)).card using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have h'': ∀ j, b i < b j → q j = r j := by
      intro j hj
      apply ih _ _ j rfl
      rw [← h']
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_of_subset (fun k hk => mem_filter.mpr ⟨mem_univ _,hj.le.trans (mem_filter.mp hk).2⟩) |>.mpr
      exact ⟨i, by simp, by simp [hj.not_ge]⟩
    have ha := h i
    rw [← Finset.add_sum_erase _ _ (by simp : i ∈ univ.filter fun j => b i ≤ b j)] at ha
    rw [← Finset.add_sum_erase _ r (by simp : i ∈ univ.filter fun j => b i ≤ b j)] at ha
    have he : ∑ j ∈ (univ.filter (fun j => b i ≤ b j)).erase i, q j = ∑ j ∈ (univ.filter (fun j => b i ≤ b j)).erase i, r j := by
      apply sum_congr rfl; intro j hj
      exact h'' _ (lt_of_le_of_ne (mem_filter.mp (mem_erase.mp hj).2).2 (fun e => (mem_erase.mp hj).1 (hi e).symm))
    linarith
open Classical in
lemma chi_table {G V J : Type} [Group G] [Finite G] [Fintype J]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) (b : J → Subgroup G) (hi : Function.Injective b)
    (hc : ∀ x, H ≤ x ↔ x ∈ Set.range b) (q : J → ℤ)
    (hz : ∀ i, (∑ j, if b i ≤ b j then q j else 0) = (if b i = ⊤ then 1 else 0)) :
    chiRep ρ H = -∑ j, q j * (Module.finrank ℂ (invariants (ρ.comp (b j).subtype)) : ℤ) := by
  classical
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite (Subgroup G)
  letI : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  have hh i := (hc _).mpr (Set.mem_range_self i)
  have he : (fun i => mob (b i) ⊤) = q := by
    apply unique_weights b hi
    intro i
    conv_rhs => rw [Finset.sum_filter,hz]
    rw [← reindex b hi (fun x => b i ≤ x) (fun x hx => (hc x).mp ((hh i).trans hx)) (fun k => mob k ⊤)]
    have hcc : (univ.filter (fun x => b i ≤ x)) = Finset.Icc (b i) ⊤ := by ext x; simp
    rw [hcc]; exact IncidenceAlgebra.sum_Icc_mu_left _ _
  unfold chiRep
  rw [reindex b hi _ (fun x => (hc x).mp)]
  simp [hh,congrFun he]

lemma finrank_split {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} (S T : Subrepresentation ρ) (hc : IsCompl S T) (K : Subgroup G) :
    Module.finrank ℂ (invariants (ρ.comp K.subtype)) =
      Module.finrank ℂ (invariants (S.toRepresentation.comp K.subtype)) +
      Module.finrank ℂ (invariants (T.toRepresentation.comp K.subtype)) := by
  have hst : IsCompl S.toSubmodule T.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.inf_eq_bot),
     codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.sup_eq_top)⟩
  let e := Submodule.prodEquivOfIsCompl S.toSubmodule T.toSubmodule hst
  let A := invariants (S.toRepresentation.comp K.subtype)
  let B := invariants (T.toRepresentation.comp K.subtype)
  let C := invariants (ρ.comp K.subtype)
  let v : A × B →ₗ[ℂ] C :=
    { toFun := fun p => ⟨e (p.1.val,p.2.val), by
                            intro k
                            change (ρ k) (p.1.val.val + p.2.val.val) = p.1.val.val + p.2.val.val
                            rw [map_add]
                            exact congrArg₂ (· + ·) (congrArg Subtype.val (p.1.property k)) (congrArg Subtype.val (p.2.property k))⟩
      map_add' := by intro _ _; ext; simp [e]; abel
      map_smul' := by intro _ _; ext; simp [e,smul_add] }
  have hi : Function.Injective v := by
    intro x y h
    have hh : e (x.1.val,x.2.val) = e (y.1.val,y.2.val) := congrArg (fun z : C => z.val) h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (e.injective hh))) (Subtype.ext (congrArg Prod.snd (e.injective hh)))
  have hs : Function.Surjective v := by
    intro c
    obtain ⟨p,hp⟩ := e.surjective c.val
    have he (k : K) : (S.toRepresentation k p.1,T.toRepresentation k p.2) = p := by
      apply e.injective
      change (ρ k) _ + (ρ k) _ = e p
      rw [← map_add]
      change (ρ k) (e p) = e p
      rw [hp]; exact c.property k
    exact ⟨(⟨p.1,fun k => congrArg Prod.fst (he k)⟩,⟨p.2,fun k => congrArg Prod.snd (he k)⟩),Subtype.ext hp⟩
  exact ((LinearEquiv.ofBijective v ⟨hi,hs⟩).finrank_eq.symm).trans Module.finrank_prod

lemma extend_sign {G : Type} [Group G] [Finite G] (H : Subgroup G) (c : ℤ)
    (hc : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
       (ρ : Representation ℂ G V), ρ.IsIrreducible → 0 ≤ c * chiRep ρ H)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) : 0 ≤ c * chiRep ρ H := by
  classical
  by_cases hs : Subsingleton V
  · haveI := hs
    simp [chiRep,Module.finrank_zero_of_subsingleton]
  haveI : Nontrivial V := not_subsingleton_iff_nontrivial.mp hs
  by_cases h : ρ.IsIrreducible
  · exact hc _ _ h
  have hnt : (⊤ : Subrepresentation ρ) ≠ ⊥ := fun h => top_ne_bot (congrArg Subrepresentation.toSubmodule h)
  haveI : Nontrivial (Subrepresentation ρ) := ⟨_,_,hnt⟩
  obtain ⟨S,hS,hS'⟩ : ∃ S : Subrepresentation ρ, S ≠ ⊥ ∧ S ≠ ⊤ := by
    by_contra! he
    exact h ⟨fun S => or_iff_not_imp_left.mpr (he S)⟩
  letI := Fintype.ofFinite G
  haveI : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  haveI : ρ.IsSemisimpleRepresentation := ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mpr inferInstance
  obtain ⟨T,hT⟩ := exists_isCompl S
  have hT' : T ≠ ⊤ := by rintro rfl; exact hS (by simpa using hT.disjoint)
  have leS := extend_sign H c hc S.toSubmodule S.toRepresentation
  have leT := extend_sign H c hc T.toSubmodule T.toRepresentation
  have hsum : chiRep ρ H = chiRep S.toRepresentation H + chiRep T.toRepresentation H := by
    unfold chiRep
    simp only [finrank_split S T hT, Nat.cast_add, mul_add, Finset.sum_add_distrib, neg_add]
  rw [hsum,mul_add]; exact add_nonneg leS leT
termination_by Module.finrank ℂ V
decreasing_by all_goals apply Submodule.finrank_lt; intro he; first | exact hS' (Subrepresentation.ext he) | exact hT' (Subrepresentation.ext he)

lemma chi_calc {J : Type} [Fintype J] (p : J → Prop) [DecidablePred p] (q : J → ℤ) (a b : ℤ)
    (hz : (∑ j, q j) = 0) : (∑ j, q j * (if p j then a else b)) =
    (∑ j, if p j then q j else 0) * (a-b) := by
  classical
  rw [sum_mul]
  have h (i : J) : q i * (if p i then a else b) = (if p i then q i else 0) * (a-b) + q i * b := by split_ifs <;> ring
  simp [h,sum_add_distrib,←sum_mul,hz]

abbrev D5 := alternatingGroup (Fin 5)
lemma simple5 : IsSimpleGroup D5 := alternatingGroup.isSimpleGroup (by norm_num)
lemma noncomm5 : ∃ x y : D5, x*y ≠ y*x := by decide
end BrownPower

open BrownPower MaskTest
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280126.main) := by
  classical
  intro h
  haveI := simple5
  let H := block D5 (⊤ : Subgroup P)
  let b (j : J) := block D5 (sg j)
  let q (j : J) := weight j.val
  have fi : Function.Injective (block D5 (P := P)) := fun i j eq => le_antisymm ((block_le _ _).mp eq.ge) ((block_le _ _).mp eq.le)
  have bi : Function.Injective b := fi.comp sg_inj
  have hc (B) : H ≤ B ↔ B ∈ Set.range b := by
    constructor
    · intro hB; obtain ⟨j,hj⟩ := complete (colors B)
      exact ⟨j,(congrArg (block D5) hj).trans (block_classification noncomm5 B hB)⟩
    · rintro ⟨j,rfl⟩; exact (block_le _ _).mpr le_top
  have btop (i : J) : b i = ⊤ ↔ i.val = 1 := by
    rw [← sg_bot]
    exact ⟨fun e => fi (e.trans block_bot.symm),fun e => (congrArg (block D5) e).trans block_bot⟩
  have hz (i : J) : (∑ j, if b i ≤ b j then q j else 0) = if b i = ⊤ then 1 else 0 := by
    rw [btop]
    by_cases hi : i.val = 1
    · simpa only [b,block_le,sg_le,q,hi,if_true] using validation.2.2.2.1 i
    · simpa only [b,block_le,sg_le,q,hi,if_false] using validation.2.2.2.1 i
  let R (x : P) := pairRep (D := D5) x
  let k : ℤ := (Module.finrank ℂ (big P D5) : ℤ) - Module.finrank ℂ (small P D5)
  have hk : 0 < k := sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt (small_lt (P := P) (D := D5)))
  have cval (x : P) : chiRep (R x) H = -(∑ j : J, if has j x then q j else 0)*k := by
    rw [chi_table (R x) H b bi hc q hz]
    have hh (j : J) : (Module.finrank ℂ (invariants ((R x).comp (b j).subtype)) : ℤ) =
        if has j x then (Module.finrank ℂ (big P D5) : ℤ) else Module.finrank ℂ (small P D5) := by
      have e := pairFix (D := D5) x (sg j)
      by_cases hx : has j x
      · rw [if_pos (show x ∈ sg j from hx)] at e
        rw [if_pos hx]; exact_mod_cast congrArg (fun S : Submodule ℂ (P → D5 → ℂ) => Module.finrank ℂ S) e
      · rw [if_neg (show x ∉ sg j from hx)] at e
        rw [if_neg hx]; exact_mod_cast congrArg (fun S : Submodule ℂ (P → D5 → ℂ) => Module.finrank ℂ S) e
    simp only [hh,chi_calc _ q _ _ validation.2.2.2.2.2.2,neg_mul,k]
  have hprod : 0 ≤ chiRep (R aa) H * chiRep (R bb) H := by
    apply extend_sign
    intro V _ _ _ ρ hρ
    rw [mul_comm]
    exact extend_sign H _ ((h _ H).2 _ ρ hρ) _ _
  have ha : (∑ j : J, if has j aa then q j else 0) = 21 := validation.2.2.2.2.1
  have hb : (∑ j : J, if has j bb then q j else 0) = -3 := validation.2.2.2.2.2.1
  rw [cval aa,cval bb,ha,hb] at hprod
  nlinarith [mul_self_pos.mpr hk.ne']