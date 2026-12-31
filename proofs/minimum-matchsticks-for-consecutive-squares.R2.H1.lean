import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2

-- Credit: @Qwert-ly
namespace Stick
open Finset
abbrev P := ZMod 144
abbrev Levels := ℕ → Finset P
def Pair (S : Finset P) (k : ℕ) : Prop :=
  ∃ p ∈ S, p + (k : P) ∈ S

structure Tower (L : Levels) : Prop where
  down : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → j ≤ 47 → L j ⊆ L i
  edge : ∀ k ∈ Icc 1 47, Pair (L k) k

def layers (x : ℕ → P) (i : ℕ) : Finset P :=
  (Icc i 47).biUnion fun k => {x k,x k + k}

theorem layers_tower (x : ℕ → P) : Tower (layers x) where
  down := by
    intro i j _ hij _ p hp
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨k,Icc_subset_Icc hij le_rfl hk,h⟩
  edge := by
    intro k hk
    have h : k ∈ Icc k 47 := mem_Icc.mpr ⟨le_rfl,(mem_Icc.mp hk).2⟩
    exact ⟨x k,mem_biUnion.mpr ⟨k,h,by simp⟩,mem_biUnion.mpr ⟨k,h,by simp⟩⟩

end Stick

namespace Stick
open Finset

def dist (x y : P) : ℕ := min (y-x).val (x-y).val
theorem sym (x y : P) : dist x y = dist y x := min_comm _ _
theorem self (x : P) : dist x x = 0 := by simp [dist]
theorem sep (x y : P) (h : 0 < dist x y) : x ≠ y := by
  rintro rfl
  rw [self] at h
  omega

theorem flipVal (x y : P) (h : x ≠ y) : (x-y).val = 144 - (y-x).val := by
  let _ : NeZero (y-x) := ⟨sub_ne_zero.mpr h.symm⟩
  rw [← neg_sub y x,ZMod.val_neg_of_ne_zero]

theorem offset (x : P) {k : ℕ} (hk : 1 ≤ k) (ku : k ≤ 47) :
    dist x (x+k) = k := by
  have eq : (x+k-x).val = k := by rw [add_sub_cancel_left,ZMod.val_natCast_of_lt (by omega)]
  have h : x ≠ x+k := by
    intro he
    rw [← he,sub_self,ZMod.val_zero] at eq
    omega
  unfold dist
  rw [flipVal x _ h,eq]
  omega

theorem bands {x y : P} {s k : ℕ} (a : 0 < s)
    (h : dist x y ∈ Icc s k) :
    (s ≤ (y-x).val ∧ (y-x).val ≤ k) ∨
    (144-k ≤ (y-x).val ∧ (y-x).val ≤ 144-s) := by
  obtain ⟨b,c⟩ := mem_Icc.mp h
  have e := flipVal x y (sep _ _ (a.trans_le b))
  unfold dist at b c
  omega

theorem noTri {x y z : P} {s k : ℕ} (a : 0 < s) (b : k ≤ 47) (c : k < s+s)
    (h : dist x y ∈ Icc s k) (g : dist y z ∈ Icc s k) (f : dist x z ∈ Icc s k) : False := by
  have h₁ := bands a h
  have h₂ := bands a g
  have h₃ := bands a f
  rw [show z-x = (y-x)+(z-y) by abel, ZMod.val_add] at h₃
  have h₄ := ZMod.val_lt (y-x)
  have h₅ := ZMod.val_lt (z-y)
  by_cases hl : (y-x).val + (z-y).val < 144
  · rw [Nat.mod_eq_of_lt hl] at h₃
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 144 ≤ (y-x).val + (z-y).val),
      Nat.mod_eq_of_lt (by omega : (y-x).val + (z-y).val - 144 < 144)] at h₃
    omega

def near (H : Finset ℕ) (S : Finset P) (x : P) : Finset P :=
  S.filter fun y => dist x y ∈ H
def hits (H : Finset ℕ) (S : Finset P) (x : P) := (near H S x).image (dist x)
def links (H : Finset ℕ) (S A : Finset P) := A.biUnion (hits H S)
def reach (H : Finset ℕ) (S A : Finset P) := links H S A ∪ links H A A

theorem mem_hits {H S x i} : i ∈ hits H S x ↔ i ∈ H ∧ ∃ y ∈ S, dist x y = i := by
  simp only [hits,near,mem_image,mem_filter]
  constructor
  · rintro ⟨y,⟨hy,e⟩,rfl⟩
    exact ⟨e,y,hy,rfl⟩
  · rintro ⟨e,y,hy,rfl⟩
    exact ⟨y,⟨hy,e⟩,rfl⟩

theorem mem_reach {H S A i} :
    i ∈ reach H S A ↔ i ∈ H ∧ ∃ x ∈ A, ∃ y ∈ S ∪ A, dist x y = i := by
  simp only [reach, links,mem_union,mem_biUnion,mem_hits]
  aesop

theorem hitSize (H S x) : (hits H S x).card ≤ (near H S x).card := card_image_le

theorem linkSize {H S A d} (hd : ∀ x, (hits H S x).card ≤ d) :
    (links H S A).card ≤ A.card*d :=
  card_biUnion_le.trans ((sum_le_sum fun x _ => hd x).trans
    (by simp))

theorem twoSize {H : Finset ℕ} {S : Finset P} {x y : P} {s k : ℕ}
    (a : 0 < s) (b : k ≤ 47) (c : k < s+s) (e : H ⊆ Icc s k) (h : dist x y ∈ H) :
    (near H S x).card + (near H S y).card ≤ S.card := by
  have dis : Disjoint (near H S x) (near H S y) := by
    refine disjoint_left.mpr fun z hz gz => ?_
    exact noTri a b c (e h) (e (mem_filter.mp gz).2) (e (mem_filter.mp hz).2)
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))

end Stick

namespace Stick
open Finset
theorem reach_insert {H : Finset ℕ} {S A : Finset P} {x : P} (h0 : 0 ∉ H) :
    reach H S (insert x A) ⊆ reach H S A ∪ hits H S x ∪ hits H A x := by
  intro i hi
  obtain ⟨e,p,hp,q,hq,eq⟩ := mem_reach.mp hi
  simp only [mem_union,mem_insert] at hp hq
  simp only [mem_union,mem_reach,mem_hits]
  rcases hp with rfl|hp
  · rcases hq with hq|rfl|hq
    · exact .inl (.inr ⟨e,q,hq,eq⟩)
    · rw [← eq,self] at e
      contradiction
    · exact .inr ⟨e,q,hq,eq⟩
  · rcases hq with hq|rfl|hq
    · exact .inl (.inl ⟨e,p,hp,q,.inl hq,eq⟩)
    · exact .inr ⟨e,p,hp,(sym ..).trans eq⟩
    · exact .inl (.inl ⟨e,p,hp,q,.inr hq,eq⟩)

theorem oneBound {H : Finset ℕ} {S A : Finset P} {x : P} (h0 : 0 ∉ H) :
    (reach H S (insert x A)).card ≤
      (reach H S A).card + (hits H S x).card + (near H A x).card := by
  refine (card_le_card (reach_insert h0)).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add (card_union_le _ _)
    (hitSize ..)

theorem rawBound {H : Finset ℕ} {S : Finset P} {d : ℕ}
    (h0 : 0 ∉ H) (hd : ∀ x, (hits H S x).card ≤ d) (A : Finset P) :
    2 * (reach H S A).card ≤ 2*A.card*d + A.card*(A.card-1) := by
  induction A using Finset.induction_on with
  | empty => simp [reach,links]
  | @insert x A hx ih =>
    rw [card_insert_of_notMem hx]
    have h := oneBound (S := S) (A := A) (x := x) h0
    have h' : (near H A x).card ≤ A.card := card_filter_le ..
    have he : A.card*(A.card-1) + A.card = A.card*A.card := by
      cases A.card <;> simp; ring
    simp only [Nat.add_sub_cancel]
    nlinarith [hd x]

theorem peelTwo {H : Finset ℕ} {S A : Finset P} {x y : P} {s k : ℕ}
    (a : 0 < s) (b : k ≤ 47) (c : k < s+s) (e : H ⊆ Icc s k)
    (h : dist x y ∈ H) {d : ℕ} (hd : ∀ z, (hits H S z).card ≤ d) :
    (reach H S (insert x (insert y A))).card ≤ (reach H S A).card +
        min S.card (2*d) + A.card + 1 := by
  have h0 : 0 ∉ H := fun hz => (not_le.mpr a) (mem_Icc.mp (e hz)).1
  have h₁ := oneBound (S := S) (A := insert y A) (x := x) h0
  have h₂ := oneBound (S := S) (A := A) (x := y) h0
  have h₃ := twoSize (S := S) a b c e h
  have h₄ := twoSize (S := A) a b c e h
  have h₅ : (near H (insert y A) x).card ≤ (near H A x).card + 1 := by
    unfold near
    rw [filter_insert, if_pos h]
    exact card_insert_le ..
  have hx := hitSize H S x
  have hy := hitSize H S y
  have := hd x
  have := hd y
  omega

theorem pairBound {H : Finset ℕ} {S : Finset P} {s k d : ℕ}
    (a : 0 < s) (b : k ≤ 47) (c : k < s+s) (e : H ⊆ Icc s k)
    (hd : ∀ z, (hits H S z).card ≤ d) (A : Finset P) :
    ∃ j : ℕ, 2*j ≤ A.card ∧
      (reach H S A).card ≤ (A.card-2*j)*d+j*min S.card (2*d)+j*(A.card-j) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ x ∈ A, ∃ y ∈ A, dist x y ∈ H
    · obtain ⟨x,hx,y,hy,h⟩ := h
      have hxy := sep x y (a.trans_le (mem_Icc.mp (e h)).1)
      let B := (A.erase x).erase y
      have hy' : y ∈ A.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
      have he : insert x (insert y B) = A := by
        unfold B
        rw [insert_erase hy', insert_erase hx]
      have hc : A.card = B.card + 2 := by
        have h₁ := card_erase_add_one hx
        have h₂ := card_erase_add_one hy'
        unfold B
        omega
      have sub : B ⊂ A := ssubset_iff_of_subset ((erase_subset ..).trans (erase_subset ..)) |>.mpr
        ⟨x,hx,fun h' => (notMem_erase x A) (mem_of_mem_erase h')⟩
      obtain ⟨j,hj,ij⟩ := ih B sub
      have hb := peelTwo (A := B) a b c e h hd
      rw [he] at hb
      refine ⟨j+1, by omega, ?_⟩
      rw [show A.card-2*(j+1)=B.card-2*j by omega,
        show A.card-(j+1)=B.card-j+1 by omega]
      nlinarith [show B.card - j + j = B.card by omega]
    · have hem : links H A A = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp hi
        obtain ⟨he,y,hy,rfl⟩ := mem_hits.mp hx'
        exact h ⟨x,hx,y,hy,he⟩
      refine ⟨0,by simp,?_⟩
      simpa [reach,hem] using (linkSize (A := A) hd)
end Stick

namespace Stick
open Finset
def cap (n r d s k : ℕ) :=
  r*d + if k < s+s then (min r (r+n-2*d))^2 / 4 else r*(r-1)/2

theorem capAlg {m j n r d : ℕ} (hm : m ≤ r) (hj : 2*j ≤ m) :
    (m-2*j)*d+j*min n (2*d)+j*(m-j) ≤ r*d+(min r (r+n-2*d))^2/4 := by
  let u := min r (r+n-2*d)
  have h₁ : min n (2*d) + m ≤ u+2*d := by unfold u; omega
  have h₂ := Nat.mul_le_mul_left j h₁
  have h₃ := congrArg (fun x => x*d) (Nat.sub_add_cancel hj)
  have h₄ := congrArg (fun x => j*x) (Nat.sub_add_cancel (by omega : j ≤ m))
  have h₅ : 4*j*u ≤ u^2+4*j*j := by
    zify
    nlinarith [sq_nonneg ((u : ℤ)-2*j)]
  have h₆ := Nat.mul_le_mul_right d hm
  change _ ≤ r*d+u^2/4
  have h₇ : 4*((m-2*j)*d+j*min n (2*d)+j*(m-j)) ≤ 4*(r*d)+u^2 := by nlinarith
  omega

theorem reachCap {H : Finset ℕ} {s k d r : ℕ} {S A : Finset P} (a : 0 < s) (b : k ≤ 47)
    (e : H ⊆ Icc s k) (hd : ∀ z, (hits H S z).card ≤ d) (ha : A.card ≤ r) :
    (reach H S A).card ≤ cap S.card r d s k := by
  unfold cap
  split
  next h =>
    obtain ⟨j,hj,hb⟩ := pairBound a b h e hd A
    exact hb.trans (capAlg ha hj)
  next =>
    have h0 : 0 ∉ H := fun hz => (not_le.mpr a) (mem_Icc.mp (e hz)).1
    have h₁ := rawBound h0 hd A
    have h₂ := Nat.mul_le_mul_right d ha
    have h₃ := Nat.mul_le_mul ha (Nat.sub_le_sub_right ha 1)
    rw [Nat.mul_assoc] at h₁
    omega

def Missing (S : Finset P) (H : Finset ℕ) : Prop := ∀ i ∈ H, ¬Pair S i

theorem sizeCap {L : Levels} (T : Tower L) {s k r d : ℕ} {H : Finset ℕ} {S : Finset P}
    (hs : 0 < s) (sk : s ≤ k) (hk : k ≤ 47) (sub : S ⊆ L s)
    (e : H ⊆ Icc s k) (hm : Missing S H) (hd : ∀ z, (hits H S z).card ≤ d)
    (hc : cap S.card r d s k < H.card) : S.card+r < (L s).card := by
  have _ := sk
  by_contra! h
  let A := L s \ S
  have ha : A.card ≤ r := by
    unfold A
    rw [card_sdiff_of_subset sub]
    omega
  refine (not_le.mpr hc) ((card_le_card ?_).trans (reachCap hs hk e hd ha))
  intro i hi
  obtain ⟨hsi,hik⟩ := mem_Icc.mp (e hi)
  obtain ⟨x,hx,hy⟩ := T.edge i (mem_Icc.mpr ⟨hs.trans_le hsi,hik.trans hk⟩)
  have h₁ := T.down hs hsi (hik.trans hk) hx
  have h₂ := T.down hs hsi (hik.trans hk) hy
  have he := offset x (hs.trans_le hsi) (hik.trans hk)
  rw [mem_reach]
  refine ⟨hi,?_⟩
  by_cases hx' : x ∈ S
  · have hy' : x+i ∉ S := fun h' => hm i hi ⟨x,hx',h'⟩
    exact ⟨_,mem_sdiff.mpr ⟨h₂,hy'⟩,x,mem_union_left _ hx',(sym ..).trans he⟩
  · have h' : x+i ∈ S ∪ A := by
      rw [show S ∪ A = L s from union_sdiff_of_subset sub]
      exact h₂
    exact ⟨_,mem_sdiff.mpr ⟨h₁,hx'⟩,_,h',he⟩
end Stick

namespace Stick
-- Credit for the distinct-distance degree estimate to @gaogentleman-beep and @brownjasonlee.
def J : Nat := 239891480364106154792283896938061673761316916640944310000766264983998814886635130673673976228070477616924880419111800182527290228843279022158171046628276963474762639103845576678861894890258644704360991420164031067012226580685622347408031890809019697430979772430881426947548245503982949012208022386548734264559004835956213895155600464350655086849
def one (i : Nat) := Nat.shiftLeft 1 (Nat.mul 8 i)
def wrap (x i : Nat) :=
  Nat.lor (Nat.shiftRight x (Nat.mul 8 i))
    (Nat.land J (Nat.shiftLeft x (Nat.mul 8 (Nat.sub 144 i))))
def nextTo (x i : Nat) := Nat.lor (wrap x i) (wrap x (Nat.sub 144 i))
def more (a d : Nat) :=
  Nat.land J (Nat.shiftRight (Nat.add a (Nat.mul (Nat.sub 127 d) J)) 7)
def below (a t : Nat) :=
  cond (Nat.beq t 0) 0 (Nat.xor J (more a (Nat.sub t 1)))
def bump (v d : Nat) := cond (Nat.beq (more v d) 0) d (Nat.succ d)
def bound (n r d : Nat) (tf : Bool) :=
  Nat.add (Nat.mul r d) (cond tf
    (let u := Nat.sub r (Nat.sub (Nat.mul 2 d) n)
     Nat.div (Nat.mul u u) 4)
    (Nat.div (Nat.mul r (Nat.sub r 1)) 2))
def deltaMask (n p d h U single : Nat) (tf : Bool) :=
  let b1 := bound (Nat.succ n) (Nat.sub p 1) (Nat.succ d) tf
  let b2 := bound (Nat.add n 2) (Nat.sub p 2) (cond tf (Nat.succ d) (Nat.add d 2)) tf
  Nat.lor (Nat.land single (below U (Nat.sub h b1)))
    (Nat.land (Nat.xor J single) (cond (Nat.ble p 1) J (below U (Nat.sub h b2))))

def scan (x n k b single : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
 | 0, _, _, _, _, _, _, total, acc =>
    cond (Nat.ble total b) (cond (Nat.ble (Nat.add total 47) b) J (below acc (Nat.succ (Nat.sub b total)))) 0
 | i+1, h, g, d, u, p, extra, total, acc =>
    let m := nextTo x (Nat.succ i)
    cond (Nat.beq (Nat.land x m) 0)
      (let G := Nat.add g m
       let D := bump G d
       let tf := Nat.ble k (Nat.succ (Nat.mul 2 i))
       let U := Nat.add u (cond (Nat.beq k (Nat.succ i)) J (Nat.lor m (wrap m k)))
       let ok := Nat.ble (Nat.succ h) (bound n p D tf)
       let P := cond ok p (Nat.succ p)
       let E := Nat.lor (cond ok extra 0) (deltaMask n P D (Nat.succ h) U single tf)
       scan x n k b single i (Nat.succ h) G D U P E (Nat.add total P) (Nat.add acc E))
      (scan x n k b single i h g d u p extra (Nat.add total p) (Nat.add acc extra))

def options (x n k b : Nat) :=
  scan x n k b (Nat.lor x (wrap x k)) k 0 0 0 0 0 0 0 0

def eachBit (f : Nat → Bool) : Nat → Nat → Nat → Bool
 | 0, z, w => cond (Nat.beq w 0) true (f z)
 | l+1, z, w => cond (Nat.beq w 0) true
     (let j := Nat.shiftLeft 1 l
      and (eachBit f l z (Nat.mod w (one j)))
        (eachBit f l (Nat.add z j) (Nat.shiftRight w (Nat.mul 8 j))))

def descend (recFn : Nat → Nat → Nat → Bool) (x n k b z : Nat) : Bool :=
  let w := Nat.mod (Nat.add z k) 144
  let yz := Nat.lor (one z) (one w)
  let a := cond (Nat.beq (Nat.mod (Nat.shiftRight (Nat.lor x (wrap x k)) (Nat.mul 8 z)) 256) 0) 2 1
  let spend := Nat.mul a k
  cond (Nat.ble spend b)
    (recFn (Nat.lor x yz) (Nat.add n a) (Nat.sub b spend)) true

def tree : Nat → Nat → Nat → Nat → Bool
 | 0, _, _, _ => false
 | i+1, x, n, b =>
    cond (Nat.beq (Nat.land x (wrap x (Nat.succ i))) 0)
      (cond (Nat.ble (Nat.succ i) b)
        (eachBit (descend (tree i) x n (Nat.succ i) b) 8 0 (options x n (Nat.succ i) b)) true)
      (tree i x n b)
end Stick

namespace Stick
open Finset
def qu (x i : ℕ) := x >>> (8*i)
def bt (x i : ℕ) := qu x i % 256
theorem quZ (x : ℕ) : qu x 0 = x := by simp [qu]
theorem quS (x i : ℕ) : qu x (i+1) = qu x i / 256 := by
  unfold qu
  rw [Nat.mul_succ, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 8]
theorem btZ (i : ℕ) : bt 0 i = 0 := by simp [bt,qu,Nat.shiftRight_eq_div_pow]
theorem btA {x y i : ℕ} (h : ∀ j ≤ i, bt x j + bt y j < 256) :
    bt (Nat.add x y) i = bt x i + bt y i := by
  have q : qu (x+y) i = qu x i + qu y i := by
    induction i with
    | zero => simp [quZ]
    | succ i ih =>
      simp only [quS, ih (fun j hj => h j (by omega))]
      have := h i (by omega)
      unfold bt at this
      omega
  have := h i le_rfl
  unfold bt at *
  rw [Nat.add_eq,q]
  omega
theorem btAnd (x y i : ℕ) : bt (Nat.land x y) i = bt x i &&& bt y i := by
  unfold bt qu
  rw [Nat.land_eq,Nat.shiftRight_and_distrib]
  exact Nat.and_mod_two_pow (n := 8)
theorem btOr (x y i : ℕ) : bt (Nat.lor x y) i = bt x i ||| bt y i := by
  unfold bt qu
  rw [Nat.lor_eq,Nat.shiftRight_or_distrib]
  exact Nat.or_mod_two_pow (n := 8)
theorem btR (x i j : ℕ) : bt (Nat.shiftRight x (Nat.mul 8 j)) i = bt x (i+j) := by
  unfold bt qu
  rw [Nat.shiftRight_eq', Nat.mul_eq, ← Nat.shiftRight_add, Nat.mul_add, add_comm (8*j)]
theorem btL0 (x i j : ℕ) (h : i < j) : bt (Nat.shiftLeft x (Nat.mul 8 j)) i = 0 := by
  have e : 8*j=8*i+(8+8*(j-i-1)) := by omega
  unfold bt qu
  rw [Nat.mul_eq,Nat.shiftLeft_eq',Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,e,
    pow_add,mul_comm (2^(8*i)),← mul_assoc,Nat.mul_div_cancel _ (by positivity),pow_add]
  rw [mul_comm (2^8), ← mul_assoc]
  exact Nat.mul_mod_left _ 256
theorem btL (x i j : ℕ) (h : j ≤ i) : bt (Nat.shiftLeft x (Nat.mul 8 j)) i = bt x (i-j) := by
  unfold bt qu
  rw [Nat.mul_eq,Nat.shiftLeft_eq',Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,show 8*i=8*j+8*(i-j) by omega,pow_add,
    ← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity)]

def rep : ℕ → ℕ
 | 0 => 0
 | i+1 => 1 + 256 * rep i
theorem eqJ : J = rep 144 := by decide +kernel
theorem repD (n t i : ℕ) (h : t < 256) (hi : i < n) : bt (t*rep n) i = t := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [bt,quZ,rep,show t*(1+256*rep n)=t+t*rep n*256 by ring,Nat.add_mul_mod_self_right]
      omega
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e : qu (t*rep (n+1)) (i+1) = qu (t*rep n) i := by
        unfold qu
        rw [show 8*(i+1)=8+8*i by omega,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 8,
          rep,show t*(1+256*rep n)=t+t*rep n*256 by ring]
        rw [show (2:ℕ)^8 = 256 by decide,show (t+t*rep n*256)/256=t*rep n by omega]
      rw [bt,e]
      exact ih n (by omega)
theorem btMul {i t : ℕ} (hi : i < 144) (ht : t < 256) : bt (Nat.mul t J) i = t := by
  rw [Nat.mul_eq,eqJ]; exact repD _ _ _ ht hi
theorem btJ {i : ℕ} (hi : i < 144) : bt J i = 1 := by
  simpa using btMul (t := 1) hi (by decide)
theorem btHi {i : ℕ} (hi : i < 144) (x : ℕ) :
    bt (Nat.land J (Nat.shiftRight x 7)) i = bt x i / 128 := by
  rw [btAnd,btJ hi,Nat.one_and_eq_mod_two]
  unfold bt qu
  rw [Nat.shiftRight_eq',← Nat.shiftRight_add,add_comm 7,Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow _ 7,show (2:ℕ)^7=128 by decide]
  omega
theorem btMore {i x d : ℕ} (hi : i < 144) (hd : d ≤ 47)
    (h : ∀ j ≤ i, bt x j ≤ 47) : bt (more x d) i = if d < bt x i then 1 else 0 := by
  rw [more,btHi hi,btA,btMul hi (by rw [Nat.sub_eq]; omega)]
  · have := h i le_rfl
    simp only [Nat.sub_eq]
    split <;> omega
  · intro j hj
    rw [btMul (by omega) (by rw [Nat.sub_eq]; omega),Nat.sub_eq]
    have := h j hj
    omega

theorem btX (x y i : ℕ) : bt (Nat.xor x y) i = bt x i ^^^ bt y i := by
  unfold bt qu
  rw [Nat.xor_eq,Nat.shiftRight_xor_distrib]
  exact Nat.xor_mod_two_pow (n := 8)
theorem btBelow {i x t : ℕ} (hi : i < 144) (ht : t ≤ 48)
    (h : ∀ j ≤ i, bt x j ≤ 47) : bt (below x t) i = if bt x i < t then 1 else 0 := by
  cases t with
  | zero => simp [below,btZ]
  | succ t =>
    rw [below,show Nat.beq (t+1) 0 = false from rfl,cond_false,btX,btJ hi,Nat.sub_eq]
    rw [btMore hi (by omega) h]
    split <;> split <;> first | decide | omega

theorem bt1 (i : ℕ) : bt 1 i = if i=0 then 1 else 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [bt,quS]
    have : qu 1 i ≤ 1 := Nat.shiftRight_le ..
    simp only [Nat.succ_ne_zero, if_false]
    omega

theorem btOne (i z : ℕ) : bt (one z) i = if i=z then 1 else 0 := by
  unfold one
  rcases lt_or_ge i z with h|h
  · rw [btL0 _ _ _ h, if_neg (by omega)]
  · rw [btL _ _ _ h, bt1]; split <;> split <;> omega

def Fit (x : ℕ) := (∀ i, 144 ≤ i → bt x i = 0) ∧ ∀ i, bt x i ≤ 1
theorem fitOr {x y} (hx : Fit x) (hy : Fit y) : Fit (Nat.lor x y) := by
  constructor
  · intro i hi
    rw [btOr,hx.1 i hi,hy.1 i hi,Nat.or_zero]
  intro i
  rw [btOr]
  have := hx.2 i
  rcases (show bt x i = 0 ∨ bt x i = 1 by omega) with h|h <;>
    rw [h] <;> have := hy.2 i <;>
    rcases (show bt y i = 0 ∨ bt y i = 1 by omega) with g|g <;> rw [g] <;> decide

theorem btJhigh {i} (h : 144 ≤ i) : bt J i = 0 := by
  have hJ : J >>> (8*144) = 0 := by decide +kernel
  unfold bt qu
  rw [show 8*i = 8*144 + 8*(i-144) by omega, Nat.shiftRight_add, hJ]
  simp [Nat.shiftRight_eq_div_pow]

theorem btWrap {x j : ℕ} (hx : Fit x) (hj : j ≤ 144) (i : ℕ) :
    bt (wrap x j) i = if i < 144 then bt x ((i+j)%144) else 0 := by
  rw [wrap,btOr,btR,btAnd,Nat.sub_eq]
  split
  next hi =>
    rw [btJ hi]
    by_cases h : i+j < 144
    · rw [btL0 _ _ _ (by omega),Nat.and_zero,Nat.or_zero,Nat.mod_eq_of_lt h]
    · rw [btL _ _ _ (by omega), hx.1 _ (by omega), Nat.zero_or,Nat.one_and_eq_mod_two,
        Nat.mod_eq_of_lt (by have := hx.2 (i-(144-j)); omega : bt x (i-(144-j)) < 2)]
      congr 1
      omega
  next hi =>
    rw [btJhigh (by omega),Nat.zero_and,Nat.or_zero,hx.1 _ (by omega)]

theorem fitWrap {x j : ℕ} (hx : Fit x) (hj : j ≤ 144) : Fit (wrap x j) := by
  constructor
  · intro i hi; rw [btWrap hx hj,if_neg (by omega)]
  · intro i; rw [btWrap hx hj]; split; exact hx.2 _; omega

theorem fitNext {x j : ℕ} (hx : Fit x) (hj : j ≤ 144) : Fit (nextTo x j) :=
  fitOr (fitWrap hx hj) (fitWrap hx (by rw [Nat.sub_eq]; omega))
end Stick

namespace Stick
open Finset

def onBit (a : Prop) [Decidable a] : ℕ := if a then 1 else 0

theorem ifOR (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0 : ℕ) ||| (if q then 1 else 0)) = if p ∨ q then 1 else 0 := by
  by_cases h : p <;> by_cases g : q <;> simp [h,g]

structure Mask (x : ℕ) (S : Finset P) : Prop where
  fit : Fit x
  atZ : ∀ z : P, bt x z.val = if z ∈ S then 1 else 0

theorem maskOne (z : P) : Mask (one z.val) {z} where
  fit := by
    have := z.val_lt
    constructor
    · intro i hi; rw [btOne,if_neg (by omega)]
    · intro i; rw [btOne]; split <;> omega
  atZ p := by
    rw [btOne]
    have h : p.val = z.val ↔ p=z :=
      ⟨fun e => by simpa using congrArg (fun k : ℕ => (k : P)) e, by rintro rfl; rfl⟩
    simp [h]

theorem maskOr {x y S T} (h : Mask x S) (g : Mask y T) : Mask (Nat.lor x y) (S ∪ T) where
  fit := fitOr h.fit g.fit
  atZ z := by rw [btOr,h.atZ,g.atZ,ifOR]; simp

theorem btRot {x j : ℕ} (hx : Fit x) (hj : j ≤ 144) (z : P) :
    bt (wrap x j) z.val = bt x (z+j : P).val := by
  have hv := z.val_lt
  rw [btWrap hx hj,if_pos hv,ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]

theorem singleAt {x k S} (mx : Mask x S) (hk : k ≤ 47) (z : P) :
    bt (Nat.lor x (wrap x k)) z.val = if z ∈ S ∨ z+k ∈ S then 1 else 0 := by
  rw [btOr,btRot mx.fit (by omega),mx.atZ,mx.atZ,ifOR]

theorem missOf {x k S} (mx : Mask x S) (hk : k ≤ 47)
    (e : Nat.land x (wrap x k) = 0) : ¬ Pair S k := by
  rintro ⟨z,h,g⟩
  have := congrArg (fun w => bt w z.val) e
  change bt (Nat.land ..) _ = bt 0 _ at this
  rw [btAnd,btRot mx.fit (by omega),mx.atZ,mx.atZ,if_pos h,if_pos g,btZ] at this
  contradiction

theorem missNext {x k S} (mx : Mask x S) (hk : k ≤ 47)
    (e : Nat.land x (nextTo x k) = 0) : ¬ Pair S k := by
  apply missOf mx hk
  have h : (x &&& wrap x k) ≤ (x &&& nextTo x k) := by
    rw [nextTo,Nat.lor_eq,Nat.and_or_distrib_left]
    exact Nat.left_le_or
  exact Nat.eq_zero_of_le_zero (h.trans_eq e)

theorem btNext {x k S} (mx : Mask x S) (_a : 0 < k) (b : k ≤ 47) (z : P) :
    bt (nextTo x k) z.val = if z+k ∈ S ∨ z-k ∈ S then 1 else 0 := by
  rw [nextTo,btOr,btRot mx.fit (by omega),Nat.sub_eq,btRot mx.fit (by omega),
    mx.atZ,mx.atZ,Nat.cast_sub (by omega : k ≤ 144)]
  rw [show ((144 : ℕ) : P) = 0 by decide,zero_sub,← sub_eq_add_neg,ifOR]

theorem distLink {k : ℕ} {S : Finset P} {z : P} (a : 0 < k) (b : k ≤ 47) :
    (∃ y ∈ S, dist z y = k) ↔ z+k ∈ S ∨ z-k ∈ S := by
  constructor
  · rintro ⟨y,hy,h⟩
    unfold dist at h
    have eq : (y-z).val = k ∨ (z-y).val = k := by omega
    rcases eq with e|e
    · rw [← e,ZMod.natCast_zmod_val]
      left; rwa [add_sub_cancel]
    · rw [← e,ZMod.natCast_zmod_val]
      right; rwa [sub_sub_cancel]
  · rintro (h|h)
    · exact ⟨_,h,offset z a b⟩
    · refine ⟨_,h,?_⟩
      rw [sym]
      simpa using (offset (z-k) a b)

theorem hitInc {H : Finset ℕ} {x k S} (mx : Mask x S) (a : 0 < k) (b : k ≤ 47)
    (hk : k ∉ H) (z : P) :
    (hits (insert k H) S z).card = (hits H S z).card + bt (nextTo x k) z.val := by
  rw [btNext mx a b]
  by_cases h : z+k ∈ S ∨ z-k ∈ S
  · have eq : hits (insert k H) S z = insert k (hits H S z) := by
      ext i
      simp only [mem_hits,mem_insert]
      by_cases hi : i = k
      · subst i; simp [distLink a b,h]
      · simp [hi]
    rw [if_pos h,eq,card_insert_of_notMem (fun e => hk (mem_hits.mp e).1)]
  · have eq : hits (insert k H) S z = hits H S z := by
      ext i
      simp only [mem_hits,mem_insert]
      by_cases hi : i = k
      · subst i; simp [distLink a b,h]
      · simp [hi]
    rw [eq,if_neg h,add_zero]

theorem htHits (H S z) : hits H S z ⊆ H := fun _ e => (mem_hits.mp e).1

theorem tfOk (n r d k i : ℕ) :
    bound n r d (Nat.ble k (Nat.succ (Nat.mul 2 i))) = cap n r d (i+1) k := by
  have eq : Nat.ble k (Nat.succ (Nat.mul 2 i)) = true ↔ k < i+1+(i+1) := by
    rw [Nat.ble_eq,Nat.mul_eq]
    omega
  unfold bound cap
  cases e : Nat.ble k (Nat.succ (Nat.mul 2 i)) <;> rw [e] at eq
  · rw [if_neg (by simp at eq; omega)]
    rfl
  · rw [if_pos (eq.mp rfl)]
    simp only [cond_true,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,pow_two]
    rw [show r-(2*d-n)=min r (r+n-2*d) by omega]
    rfl
end Stick

namespace Stick

theorem onePow (j : ℕ) : one j = 2^(8*j) := by
  simp [one,Nat.shiftLeft_eq]
theorem btLimit {i j : ℕ} (h : i < j) (w : ℕ) :
    bt (Nat.mod w (one j)) i = bt w i := by
  have e : 8*j=8*i+(8+8*(j-i-1)) := by omega
  unfold bt qu
  change ((w % one j) >>> (8*i)) % 256 = _
  rw [onePow,e,pow_add,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.mod_mul_right_div_self,pow_add]
  exact Nat.mod_mul_right_mod _ 256 _

theorem eachSound {f : ℕ → Bool} {l z w i : ℕ} (hi : i < 2^l) (hw : bt w i ≠ 0)
    (h : eachBit f l z w = true) : f (z+i) = true := by
  have ne {w i : ℕ} (hw : bt w i ≠ 0) : Nat.beq w 0 = false := by
    cases e : Nat.beq w 0
    · rfl
    · rw [Nat.beq_eq] at e
      exact (hw (by rw [e,btZ])).elim
  induction l generalizing z w i with
  | zero =>
    rw [eachBit,ne hw,cond_false] at h
    rw [show i = 0 by omega,add_zero]
    exact h
  | succ l ih =>
    rw [eachBit,ne hw,cond_false,show Nat.shiftLeft 1 l = 2^l by simp [Nat.shiftLeft_eq],
      Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hl : i < 2^l
    · apply ih hl _ h.1
      · rwa [btLimit hl]

    · have hw' : bt (Nat.shiftRight w (Nat.mul 8 (2^l))) (i-2^l) ≠ 0 := by
        rwa [btR,Nat.sub_add_cancel (by omega)]
      rw [show z+i=z+2^l+(i-2^l) by omega]
      apply ih (by omega) hw' h.2

end Stick

namespace Stick
open Finset
def duo (z : P) (k : ℕ) : Finset P := {z,z+k}

structure Frame (L : Levels) (S : Finset P) (x k : ℕ) (z : P) : Prop where
  T : Tower L
  mx : Mask x S
  pos : 0 < k
  hi : k ≤ 47
  miss : ¬ Pair S k
  sub : S ∪ duo z k ⊆ L k

variable {L : Levels} {S : Finset P} {x k : ℕ} {z : P}

theorem plusCard (F : Frame L S x k z) :
    (S ∪ duo z k).card = S.card + if z ∈ S ∨ z+k ∈ S then 1 else 2 := by
  have hm : z ∈ S → z+k ∉ S := fun h g => F.miss ⟨_,h,g⟩
  have hn : z ≠ z+k := sep _ _ (by rw [offset z F.pos F.hi]; exact F.pos)
  rw [union_comm,duo,insert_union,singleton_union]
  by_cases h : z ∈ S
  · rw [if_pos (Or.inl h),insert_eq_of_mem (mem_insert_of_mem h),card_insert_of_notMem (hm h)]
  rw [card_insert_of_notMem (by simp [h,hn] : z ∉ insert (z+k) S)]
  by_cases g : z+k ∈ S
  · rw [if_pos (Or.inr g),insert_eq_of_mem g]
  simp [h,g]

theorem subAt (F : Frame L S x k z) {s : ℕ} (a : 0 < s) (b : s ≤ k) :
    S ∪ duo z k ⊆ L s := F.sub.trans (F.T.down a b F.hi)

theorem addHits {H H' : Finset ℕ} {A : Finset P} (sub : H' ⊆ H)
    {d : ℕ} (hd : ∀ y, (hits H S y).card ≤ d) (y : P) :
    (hits H' (S ∪ A) y).card ≤ d + (near H' (A \ S) y).card := by
  have h : hits H' (S ∪ A) y ⊆ hits H S y ∪ hits H' (A \ S) y := by
    intro i hi
    obtain ⟨e,w,hw,eq⟩ := mem_hits.mp hi
    by_cases hw' : w ∈ S
    · exact mem_union_left _ (mem_hits.mpr ⟨sub e,w,hw',eq⟩)
    · exact mem_union_right _ (mem_hits.mpr ⟨e,w,mem_sdiff.mpr
        ⟨(mem_union.mp hw).resolve_left hw',hw'⟩,eq⟩)
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add (hd y) (hitSize ..)))

theorem boost (F : Frame L S x k z) {i d : ℕ} (isk : i+1 ≤ k) {H H' : Finset ℕ}
    (sub : H' ⊆ H) (inc : H ⊆ Icc (i+1) k) (hd : ∀ y, (hits H S y).card ≤ d)
    (y : P) :
    (hits H' (S ∪ duo z k) y).card ≤
      if k < (i+1)+(i+1) then d+1 else d+((S ∪ duo z k).card-S.card) := by
  apply (addHits sub hd y).trans
  have eq : (duo z k \ S).card = (S ∪ duo z k).card-S.card := by
    rw [← card_sdiff_of_subset (subset_union_left (s₁ := S) (s₂ := duo z k))]
    congr 1; ext; simp; tauto
  split
  next tf =>
    apply Nat.add_le_add_left
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,du⟩ := mem_filter.mp hu
    obtain ⟨hv,dv⟩ := mem_filter.mp hv
    have hu' := (mem_sdiff.mp hu).1
    have hv' := (mem_sdiff.mp hv).1
    simp only [duo,mem_insert,mem_singleton] at hu' hv'
    have ht : dist z (z+k) ∈ Icc (i+1) k := by
      rw [offset z F.pos F.hi]; exact mem_Icc.mpr ⟨isk,le_rfl⟩
    rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl
    · rfl
    · exact (noTri (by omega) F.hi tf (inc (sub du)) ht (inc (sub dv))).elim
    · exact (noTri (by omega) F.hi tf (inc (sub dv)) ht (inc (sub du))).elim
    · rfl
  next => exact Nat.add_le_add le_rfl ((card_filter_le ..).trans_eq eq)
end Stick

namespace Stick
open Finset

def Tiny (v a : ℕ) := ∀ i < 144, bt v i ≤ a
theorem tinyOr {v w} (a : Tiny v 1) (b : Tiny w 1) : Tiny (Nat.lor v w) 1 := by
  intro i hi
  rw [btOr]
  have ha := a i hi
  have hb := b i hi
  rcases (show bt v i = 0 ∨ bt v i = 1 by omega) with h|h <;>
    rcases (show bt w i = 0 ∨ bt w i = 1 by omega) with g|g <;>
    rw [h,g] <;> decide

theorem belowSmall {v t} (hv : Tiny v 47) (ht : t ≤ 48) : Tiny (below v t) 1 := by
  intro i hi
  rw [btBelow hi ht (fun j hj => hv j (hj.trans_lt hi))]
  split <;> decide

theorem btLowRule {u v b i : ℕ} (hi : i < 144) (hu : Tiny u 47) (hv : v ≤ 47)
    (e : bt (below u (Nat.sub v b)) i = 1) :
    b < v - bt u i := by
  have ht : Nat.sub v b ≤ 48 := (Nat.sub_le v b).trans (hv.trans (by decide))
  rw [btBelow hi ht (fun j hj => hu j (hj.trans_lt hi)),Nat.sub_eq] at e
  split at e <;> omega

end Stick

namespace Stick
theorem tinyPick {a b : ℕ} (s : ℕ) (ha : Tiny a 1) (hb : Tiny b 1) :
    Tiny (Nat.lor (Nat.land s a) (Nat.land (Nat.xor J s) b)) 1 := by
  apply tinyOr
  · intro i hi; rw [btAnd]; exact Nat.and_le_right.trans (ha i hi)
  · intro i hi; rw [btAnd]; exact Nat.and_le_right.trans (hb i hi)

theorem tinyTest {h u : ℕ} (hh : h ≤ 47) (hu : Tiny u 47) (c : ℕ) :
    Tiny (below u (Nat.sub h c)) 1 :=
  belowSmall hu (by rw [Nat.sub_eq]; omega)

theorem tinyJ : Tiny J 1 := fun _ hj => le_of_eq (btJ hj)

theorem tinyCond {b : ℕ} (e : Bool) (h : Tiny b 1) : Tiny (cond e J b) 1 := by
  cases e <;> simp only [cond_false,cond_true]
  · exact h
  · exact tinyJ

theorem deltaSmall {h u} (hu : Tiny u 47) (hh : h ≤ 47) (n p d single : ℕ) (tf : Bool) :
    Tiny (deltaMask n p d h u single tf) 1 := by
  unfold deltaMask
  exact tinyPick single (tinyTest hh hu _) (tinyCond _ (tinyTest hh hu _))
end Stick

namespace Stick
open Finset
variable {L : Levels} {S : Finset P} {x k : ℕ} {z : P}
def ov (x k s : ℕ) :=
  cond (Nat.beq k s) J (Nat.lor (nextTo x s) (wrap (nextTo x s) k))

theorem ovSmall {s} (mx : Mask x S) (hk : k ≤ 47) (hs : s ≤ 47) :
    Tiny (ov x k s) 1 := by
  intro j hj
  unfold ov
  cases Nat.beq k s
  · rw [cond_false]
    have hm := fitNext mx.fit (j := s) (by omega)
    exact (fitOr hm (fitWrap hm (j := k) (by omega))).2 j
  · rw [cond_true,btJ hj]

theorem pairCases {s} (F : Frame L S x k z) (a : 0 < s) (b : s ≤ k)
    (hm : ¬Pair S s) (e : Pair (S ∪ duo z k) s) :
    s=k ∨ (∃ y ∈ S, dist z y=s) ∨ (∃ y ∈ S, dist (z+k) y=s) := by
  obtain ⟨w,hw,hw'⟩ := e
  have hf := offset w a (b.trans F.hi)
  have hk := offset z F.pos F.hi
  have hp : w ≠ w+s := sep _ _ (by rw [hf]; exact a)
  have nh : w ∈ S → w+s ∈ S → False := fun h g => hm ⟨w,h,g⟩
  simp only [duo,mem_union,mem_insert,mem_singleton] at hw hw'
  rcases hw with h|h|h <;> rcases hw' with g|g|g
  · exact (nh h g).elim
  · exact .inr (.inl ⟨w,h,by rw [← g,sym,hf]⟩)
  · exact .inr (.inr ⟨w,h,by rw [← g,sym,hf]⟩)
  · exact .inr (.inl ⟨_,g,by rw [← h,hf]⟩)
  · exact (hp (h.trans g.symm)).elim
  · rw [g,h,hk] at hf; exact .inl hf.symm
  · exact .inr (.inr ⟨_,g,by rw [← h,hf]⟩)
  · rw [g,h,sym,hk] at hf; exact .inl hf.symm
  · exact (hp (h.trans g.symm)).elim

theorem ovHit {s} (F : Frame L S x k z) (a : 0 < s) (b : s ≤ k)
    (hm : ¬Pair S s) (e : Pair (S ∪ duo z k) s) : bt (ov x k s) z.val = 1 := by
  unfold ov
  cases ht : Nat.beq k s
  · have hl := b.trans F.hi
    rw [cond_false,btOr,btRot (fitNext F.mx.fit (by omega)) (by have := F.hi; omega),
      btNext F.mx a hl,btNext F.mx a hl,ifOR]
    have hn : k ≠ s := by intro eq; rw [eq,Nat.beq_refl] at ht; contradiction
    apply if_pos
    rw [← distLink a hl,← distLink a hl]
    exact (pairCases F a b hm e).resolve_left (Ne.symm hn)
  · rw [cond_true,btJ z.val_lt]

def Stats (S : Finset P) (k : ℕ) (z : P) (i h g d u : ℕ) : Prop :=
  ∃ H C : Finset ℕ, H ⊆ Icc (i+1) k ∧ Missing S H ∧ H.card = h ∧
    (∀ y : P, bt g y.val = (hits H S y).card) ∧
    (∀ y : P, (hits H S y).card ≤ d) ∧ d ≤ h ∧
    C ⊆ H ∧ Missing (S ∪ duo z k) C ∧ h - bt u z.val ≤ C.card ∧ Tiny u h

theorem statsZero (S k z) : Stats S k z k 0 0 0 0 := by
  refine ⟨∅,∅,by simp,by simp [Missing],rfl,?_,?_,le_rfl,by simp,by simp [Missing],?_,?_⟩
  all_goals simp [Tiny,btZ,hits,near]

theorem statsHold {i h g d u} (A : Stats S k z (i+1) h g d u) : Stats S k z i h g d u := by
  obtain ⟨H,C,hc,t⟩ := A
  exact ⟨H,C,hc.trans (Icc_subset_Icc (by omega) le_rfl),t⟩

theorem tinyG {v h : ℕ} {H : Finset ℕ} (e : H.card = h)
    (g : ∀ y : P, bt v y.val = (hits H S y).card) : Tiny v h := by
  intro j hj
  specialize g (j : P)
  rw [ZMod.val_natCast_of_lt hj] at g
  exact g.le.trans ((card_le_card (htHits ..)).trans_eq e)

theorem bumpOK {w d : ℕ} (h : Tiny w 47) (hd : d ≤ 47) (step : Tiny w (d+1)) :
    Tiny w (bump w d) := by
  intro j hj
  unfold bump
  cases e : Nat.beq (more w d) 0
  · exact step j hj
  · rw [Nat.beq_eq] at e
    have he := btMore hj hd (fun l hl => h l (by omega))
    rw [e,btZ] at he
    simp only [cond_true]
    split at he <;> omega
end Stick

namespace Stick
open Finset
variable {L : Levels} {S : Finset P} {x k : ℕ} {z : P}
theorem statsGrow (F : Frame L S x k z)
    {i h g d u} (isk : i+1 ≤ k)
    (A : Stats S k z (i+1) h g d u) (hm : ¬Pair S (i+1)) :
    Stats S k z i (h+1) (Nat.add g (nextTo x (i+1)))
      (bump (Nat.add g (nextTo x (i+1))) d) (Nat.add u (ov x k (i+1))) := by
  obtain ⟨H,C,inc,miss,eq,hg,hd,dh,sub,cm,cv,tu⟩ := A
  have hn : i+1 ∉ H := fun e => by have := (mem_Icc.mp (inc e)).1; omega
  have hle : h+1 ≤ 47 := by
    have := card_le_card inc
    rw [Nat.card_Icc] at this
    have := F.hi
    omega
  have he : (insert (i+1) H).card = h+1 := by rw [card_insert_of_notMem hn,eq]
  have hk := F.hi
  have tg := tinyG eq hg
  have tn := fitNext F.mx.fit (j := i+1) (by omega)
  have to' := ovSmall F.mx hk (isk.trans hk)
  have gu : Tiny (Nat.add u (ov x k (i+1))) (h+1) := by
    intro j hj
    rw [btA]
    · exact Nat.add_le_add (tu j hj) (to' j hj)
    · intro l hl
      have ha := tu l (by omega)
      have hb := to' l (by omega)
      omega
  have repG : ∀ y : P, bt (Nat.add g (nextTo x (i+1))) y.val =
      (hits (insert (i+1) H) S y).card := by
    intro y
    rw [hitInc F.mx (by omega) (by omega) hn,btA,hg]
    intro j hj
    have hy := y.val_lt
    have h₁ := tg j (by omega)
    have h₂ := tn.2 j
    omega
  have td : Tiny (Nat.add g (nextTo x (i+1))) (d+1) := by
    intro j hj
    have ee := repG (j : P)
    rw [ZMod.val_natCast_of_lt hj,hitInc F.mx (by omega) (by omega) hn] at ee
    exact ee.le.trans (Nat.add_le_add (hd _) (tn.2 _))
  have td' := bumpOK (fun j hj => (tinyG he repG j hj).trans hle) (by omega : d ≤ 47) td
  classical
  let C' := if Pair (S ∪ duo z k) (i+1) then C else insert (i+1) C
  refine ⟨insert (i+1) H,C',insert_subset (mem_Icc.mpr ⟨le_rfl,isk⟩)
    (inc.trans (Icc_subset_Icc (by omega) le_rfl)),?_,he,repG,?_,?_,?_,?_,?_,gu⟩
  · intro j hj; rcases mem_insert.mp hj with rfl|hh
    · exact hm
    · exact miss j hh
  · intro y; rw [← repG]; exact td' _ y.val_lt
  · unfold bump; cases Nat.beq _ 0 <;> simp <;> omega
  · unfold C'; split
    · exact sub.trans (subset_insert ..)
    · exact insert_subset_insert _ sub
  · unfold C'; split
    · exact cm
    next hnot =>
      intro j hj; rcases mem_insert.mp hj with rfl|hh
      · exact hnot
      · exact cm j hh
  · rw [btA]
    · unfold C'; split
      next he' => rw [ovHit F (by omega) isk hm he']; omega
      next => rw [card_insert_of_notMem (fun h => hn (sub h))]; omega
    · intro j hj
      have hz := z.val_lt
      have h₁ := tu j (by omega)
      have h₂ := to' j (by omega)
      omega
end Stick

namespace Stick
open Finset
theorem c1 {x a b i : ℕ} (hx : bt x i = 1) (hi : i < 144)
    (ha : bt a i ≤ 1)
    (e : bt (Nat.lor (Nat.land x a) (Nat.land (Nat.xor J x) b)) i = 1) :
    bt a i = 1 := by
  rw [btOr,btAnd,btAnd,btX,btJ hi,hx,show (1:ℕ) ^^^ 1 = 0 by decide,Nat.zero_and,
    Nat.or_zero,Nat.one_and_eq_mod_two,Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha)] at e
  exact e
theorem c2 {x a b i : ℕ} (hx : bt x i = 0) (hi : i < 144)
    (hb : bt b i ≤ 1)
    (e : bt (Nat.lor (Nat.land x a) (Nat.land (Nat.xor J x) b)) i = 1) :
    bt b i = 1 := by
  rw [btOr,btAnd,btAnd,btX,btJ hi,hx,Nat.zero_and,Nat.zero_or,
    show (1:ℕ) ^^^ 0 = 1 by decide,Nat.one_and_eq_mod_two,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb)] at e
  exact e
theorem rule1 {n p d h u single i tf} (hu : Tiny u 47) (hh : h ≤ 47) (hi : i < 144)
    (hs : bt single i = 1) (e : bt (deltaMask n p d h u single tf) i = 1) :
    bound (n+1) (p-1) (d+1) tf < h - bt u i := by
  unfold deltaMask at e
  have H := c1 hs hi (belowSmall (t := Nat.sub h (bound (n+1) (p-1) (d+1) tf))
    hu (by rw [Nat.sub_eq]; omega) i hi) e
  exact btLowRule hi hu hh H

theorem orLow {u i h p B : ℕ} (hi : i < 144) (hu : Tiny u 47) (hh : h ≤ 47)
    (e : bt (cond (Nat.ble p 1) J (below u (Nat.sub h B))) i = 1) :
    p ≤ 1 ∨ B < h - bt u i := by
  cases ep : Nat.ble p 1
  · rw [ep,cond_false] at e
    exact Or.inr (btLowRule hi hu hh e)
  · exact Or.inl (Nat.le_of_ble_eq_true ep)
theorem rule2 {n p d h u single i tf} (hu : Tiny u 47) (hh : h ≤ 47) (hi : i < 144)
    (hs : bt single i = 0) (e : bt (deltaMask n p d h u single tf) i = 1) :
    p ≤ 1 ∨ bound (n+2) (p-2) (cond tf (d+1) (d+2)) tf < h - bt u i := by
  let B := bound (Nat.add n 2) (Nat.sub p 2) (cond tf (Nat.succ d) (Nat.add d 2)) tf
  have H := c2 hs hi (tinyCond (Nat.ble p 1) (tinyTest hh hu B) i hi) e
  exact orLow hi hu hh H

variable {L : Levels} {S : Finset P} {x k : ℕ} {z : P}
theorem deltaRule (F : Frame L S x k z)
    {i p d u : ℕ} (isk : i+1 ≤ k) {H H' : Finset ℕ}
    (sub : H' ⊆ H) (inc : H ⊆ Icc (i+1) k) (hd : ∀ y, (hits H S y).card ≤ d)
    (hm : Missing (S ∪ duo z k) H') (hu : Tiny u 47) (hh : H.card ≤ 47)
    (hv : H.card - bt u z.val ≤ H'.card)
    (ed : bt (deltaMask S.card p d H.card u (Nat.lor x (wrap x k))
          (Nat.ble k (Nat.succ (Nat.mul 2 i)))) z.val = 1) :
    S.card+p < (L (i+1)).card := by
  have hc := plusCard F
  have hs := subAt F (show 0 < i+1 by omega) isk
  have hd' := boost F isk sub inc hd
  have hcard := card_le_card hs
  have hpos := z.val_lt

  by_cases ha : z ∈ S ∨ z+k ∈ S
  · rw [if_pos ha] at hc
    have he := rule1 (single := Nat.lor x (wrap x k)) hu hh hpos (by rw [singleAt F.mx F.hi,if_pos ha]) ed
    rw [tfOk, ← hc] at he
    have hd₁ : ∀ y, (hits H' (S ∪ duo z k) y).card ≤ d+1 := by
      intro y
      specialize hd' y
      split at hd' <;> omega
    have h := sizeCap F.T (by omega) isk F.hi hs (sub.trans inc) hm hd₁ (he.trans_le hv)
    omega
  · rw [if_neg ha] at hc
    rcases rule2 (single := Nat.lor x (wrap x k)) hu hh hpos (by rw [singleAt F.mx F.hi,if_neg ha]) ed with h|he
    · omega
    rw [tfOk, ← hc] at he
    have ht : Nat.ble k (Nat.succ (Nat.mul 2 i)) = true ↔ k < i+1+(i+1) := by
      rw [Nat.ble_eq,Nat.mul_eq]; omega
    have hd₂ : ∀ y, (hits H' (S ∪ duo z k) y).card ≤
        cond (Nat.ble k (Nat.succ (Nat.mul 2 i))) (d+1) (d+2) := by
      intro y
      specialize hd' y
      cases et : Nat.ble k (Nat.succ (Nat.mul 2 i)) <;>
        rw [et] at ht <;> simp at ht <;> simp only [cond_false,cond_true] <;>
        split at hd' <;> omega
    have h := sizeCap F.T (by omega) isk F.hi hs (sub.trans inc) hm hd₂ (he.trans_le hv)
    omega
end Stick

namespace Stick
open Finset
variable {L : Levels} {S : Finset P} {x k : ℕ} {z : P}

def charge (L : Levels) (n : ℕ) : ℕ → ℕ
 | 0 => 0
 | i+1 => charge L n i + ((L (i+1)).card - n)

def Paid (L : Levels) (n i p : ℕ) : Prop := ∀ s, 0 < s → s ≤ i → n+p ≤ (L s).card

theorem paidDown (T : Tower L) {k n p} (hk : k ≤ 47) (h : n+p ≤ (L k).card) :
    Paid L n k p :=
  fun _ ha hb => h.trans (card_le_card (T.down ha hb hk))

theorem capStep (F : Frame L S x k z)
    {i h g d u p : ℕ} (isk : i+1 ≤ k)
    (st : Stats S k z i h g d u) (hp : S.card+p ≤ (L (i+1)).card) :
    S.card + cond (Nat.ble h (bound S.card p d (Nat.ble k (Nat.succ (Nat.mul 2 i))))) p (Nat.succ p)
      ≤ (L (i+1)).card := by
  rw [tfOk]
  cases et : Nat.ble h (cap S.card p d (i+1) k)
  · obtain ⟨H,C,inc,hm,eq,_,hd,_⟩ := st
    have hc : cap S.card p d (i+1) k < H.card := by
      rw [eq]
      exact lt_of_not_ge (fun h => by rw [Nat.ble_eq_true_of_le h] at et; contradiction)
    have sub := (subset_union_left (s₂ := duo z k)).trans (subAt F (by omega) isk)
    have := sizeCap F.T (by omega) isk F.hi sub inc hm hd hc
    exact this
  · exact hp

theorem extraStep (F : Frame L S x k z) {i h g d u p : ℕ} (isk : i+1 ≤ k)
    (st : Stats S k z i h g d u)
    (hp : S.card+p ≤ (L (i+1)).card) :
    let A := deltaMask S.card p d h u (Nat.lor x (wrap x k)) (Nat.ble k (Nat.succ (Nat.mul 2 i)))
    Tiny A 1 ∧ S.card + (p+bt A z.val) ≤ (L (i+1)).card := by
  obtain ⟨H,C,inc,hm,rfl,_,hd,_,sub,cm,cv,hu⟩ := st
  have hh := card_le_card inc
  rw [Nat.card_Icc] at hh
  have hk := F.hi
  have hh' : H.card ≤ 47 := by omega
  have hu' : Tiny u 47 := fun j hj => (hu j hj).trans hh'
  intro A
  have hd' : Tiny A 1 := deltaSmall hu' hh' _ _ _ _ _
  refine ⟨hd',?_⟩
  have hv := hd' _ z.val_lt
  by_cases he : bt A z.val = 1
  · have h' := deltaRule (p := p) F isk sub inc hd cm hu' hh' cv he
    omega
  · omega
end Stick

namespace Stick
open Finset
variable {L : Levels} {S : Finset P} {x k : ℕ} {z : P}

structure Ticket (L : Levels) (S : Finset P) (z : P) (b i p extra total acc : ℕ) : Prop where
  small : Tiny extra 1
  low : Paid L S.card i (p+bt extra z.val)
  ag : Tiny acc (47-i)
  pay : total + bt acc z.val + charge L S.card i ≤ b

theorem moveTicket {b i p extra total acc p' e : ℕ}
    (F : Frame L S x k z) (isk : i+1 ≤ k)
    (a : Ticket L S z b (i+1) p extra total acc)
    (sm : Tiny e 1) (lo : S.card+(p'+bt e z.val) ≤ (L (i+1)).card) :
    Ticket L S z b i p' e (Nat.add total p') (Nat.add acc e) := by
  have hi := F.hi
  have ha (j) (hj : j < 144) : bt (Nat.add acc e) j = bt acc j + bt e j := by
    rw [btA]
    intro l hl
    have h₁ := a.ag l (by omega)
    have h₂ := sm l (by omega)
    omega
  refine ⟨sm,fun s h g => paidDown F.T (by omega : i+1 ≤ 47) lo s h (by omega),?_,?_⟩
  · intro j hj
    rw [ha j hj]
    have h₁ := a.ag j hj
    have h₂ := sm j hj
    omega
  · rw [ha z.val z.val_lt, Nat.add_eq]
    have h := a.pay
    rw [charge] at h
    omega

theorem bitBound {v w n p c : ℕ} (a : v ≤ 1) (b : w ≤ 1) (h : n+(p+v) ≤ c)
    (g : n+(p+w) ≤ c) : n+(p+(v ||| w)) ≤ c := by
  rcases (show v=0 ∨ v=1 by omega) with rfl|rfl <;>
    rcases (show w=0 ∨ w=1 by omega) with rfl|rfl <;> simp_all

theorem addExtra {b i p extra total acc h g d u : ℕ}
    (F : Frame L S x k z) (isk : i+1 ≤ k)
    (a : Ticket L S z b (i+1) p extra total acc)
    (st : Stats S k z i h g d u) :
    let tf := Nat.ble k (Nat.succ (Nat.mul 2 i))
    let ok := Nat.ble h (bound S.card p d tf)
    let P := cond ok p (Nat.succ p)
    let E := Nat.lor (cond ok extra 0) (deltaMask S.card P d h u (Nat.lor x (wrap x k)) tf)
    Ticket L S z b i P E (Nat.add total P) (Nat.add acc E) := by
  intro tf ok P E
  have hp := a.low _ (by omega) (le_refl _)
  have hn : S.card+P ≤ (L (i+1)).card := capStep F isk st (by omega)
  obtain ⟨hd,hq⟩ := extraStep F isk st hn
  have hs : Tiny (cond ok extra 0) 1 := by
    cases ok
    · intro j hj; exact (btZ j).le.trans (by decide)
    · exact a.small
  apply moveTicket F isk a (tinyOr hs hd)
  rw [btOr]
  have h₁ := hs z.val z.val_lt
  have h₂ := hd z.val z.val_lt
  have h₃ : S.card+(P+bt (cond ok extra 0) z.val) ≤ (L (i+1)).card := by
    unfold P at hn ⊢
    cases eo : ok
    · rw [eo,cond_false] at hn; simp only [cond_false,btZ,add_zero]; exact hn
    · exact hp
  exact bitBound h₁ h₂ h₃ hq
end Stick

namespace Stick
open Finset
variable {L : Levels} {S : Finset P} {x k : ℕ} {z : P}

theorem finishTicket {b p e total acc : ℕ} (A : Ticket L S z b 0 p e total acc) :
    bt (cond (Nat.ble total b)
      (cond (Nat.ble (Nat.add total 47) b) J (below acc (Nat.succ (Nat.sub b total)))) 0) z.val = 1 := by
  have hp := A.pay
  rw [charge] at hp
  have ht : total ≤ b := by omega
  rw [Nat.ble_eq_true_of_le ht,cond_true]
  cases he : Nat.ble (Nat.add total 47) b
  · have hn : ¬ total+47 ≤ b := fun h => by rw [Nat.ble_eq_true_of_le h] at he; contradiction
    rw [cond_false,Nat.sub_eq,btBelow z.val_lt (by omega)
      (fun j hj => A.ag j (hj.trans_lt z.val_lt)),if_pos (by omega)]
  · rw [cond_true,btJ z.val_lt]

theorem scanSound (F : Frame L S x k z) {b i h g d u p e total acc : ℕ}
    (ik : i ≤ k) (st : Stats S k z i h g d u)
    (ticket : Ticket L S z b i p e total acc) :
    bt (scan x S.card k b (Nat.lor x (wrap x k)) i h g d u p e total acc) z.val = 1 := by
  induction i generalizing h g d u p e total acc with
  | zero => rw [scan]; exact finishTicket ticket
  | succ i ih =>
    rw [scan]
    cases em : Nat.beq (Nat.land x (nextTo x (Nat.succ i))) 0
    · rw [cond_false]
      exact ih (by omega) (statsHold st) (moveTicket F ik ticket ticket.small
        (ticket.low _ (by omega) le_rfl))
    · rw [cond_true]
      have hm := missNext F.mx (ik.trans F.hi) (Nat.eq_of_beq_eq_true em)
      have st' := statsGrow F ik st hm
      exact ih (by omega) st' (addExtra F ik ticket st')

theorem optionsSound (F : Frame L S x k z) {b : ℕ}
    (hb : charge L S.card k ≤ b) : bt (options x S.card k b) z.val = 1 := by
  apply scanSound F le_rfl (statsZero S k z)
  refine ⟨fun i _ => by rw [btZ]; decide,?_,fun i _ => by rw [btZ]; omega,?_⟩
  · intro s hs sk
    rw [btZ,add_zero,add_zero]
    exact card_le_card (subset_union_left.trans (subAt F hs sk))
  · simpa only [btZ,zero_add] using hb
end Stick

namespace Stick
open Finset

def Valid (i x n b : ℕ) : Prop :=
  ∀ (L : Levels) (S : Finset P), Tower L → Mask x S → S.card = n →
    (∀ s, 0 < s → s ≤ i → S ⊆ L s) → charge L n i ≤ b → False

theorem chargeMono (L n) {i j : ℕ} (h : i ≤ j) : charge L n i ≤ charge L n j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [charge]; exact ih.trans (Nat.le_add_right ..)

theorem relax {i j x n b} (h : i ≤ j) (v : Valid i x n b) : Valid j x n b :=
  fun L S T mx sc ls hc => v L S T mx sc
    (fun s hs si => ls s hs (si.trans h)) ((chargeMono _ _ h).trans hc)

theorem payFresh {L : Levels} {n a i : ℕ}
    (hs : ∀ s, 0 < s → s ≤ i → n+a ≤ (L s).card) :
    charge L n i = charge L (n+a) i + a*i := by
  induction i with
  | zero => simp [charge]
  | succ i ih =>
    have := hs (i+1) (by omega) le_rfl
    rw [charge, charge,ih (fun s h t => hs s h (by omega)),Nat.mul_succ]
    omega

def go (i x n b z : ℕ) : Prop :=
  let w := Nat.mod (Nat.add z (i+1)) 144
  let yz := Nat.lor (one z) (one w)
  let a := cond (Nat.beq (bt (Nat.lor x (wrap x (i+1))) z) 0) 2 1
  a*(i+1) ≤ b → Valid i (Nat.lor x yz) (n+a) (b-a*(i+1))

theorem applyGo {L S x i z b} (F : Frame L S x (i+1) z)
    (hc : charge L S.card (i+1) ≤ b) (g : go i x S.card b z.val) : False := by
  let a := if z ∈ S ∨ z + ((i+1 : ℕ) : P) ∈ S then 1 else 2
  have sc : (S ∪ duo z (i+1)).card = S.card + a := plusCard F
  have allSub : ∀ s, 0 < s → s ≤ i+1 → S ∪ duo z (i+1) ⊆ L s := fun _ h h' => subAt F h h'
  have cc := payFresh (L := L) (n := S.card) (a := a) (i := i+1)
    (fun s h h' => sc.ge.trans (card_le_card (allSub s h h')))
  have mask : Mask (Nat.lor x (Nat.lor (one z.val) (one ((z+((i+1 : ℕ):P)):P).val)))
      (S ∪ duo z (i+1)) := by
    simpa [duo] using maskOr F.mx (maskOr (maskOne z) (maskOne (z+((i+1:ℕ):P))))
  have hz : Nat.mod (Nat.add z.val (i+1)) 144 = (z+((i+1:ℕ):P) : P).val := by
    rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]; rfl
  have he : (cond (Nat.beq (bt (Nat.lor x (wrap x (i+1))) z.val) 0) 2 1 : ℕ) = a := by
    rw [singleAt F.mx F.hi]
    unfold a; split <;> rfl
  unfold go at g
  dsimp only at g
  rw [he,hz] at g
  exact g (by omega) L _ F.T mask sc (fun s h t => allSub s h (by omega))
    ((chargeMono L (S.card+a) (show i ≤ i+1 by omega)).trans (by omega))

def Segment (i x n b lo hi : ℕ) : Prop :=
  ∀ z, z < 144 → lo ≤ z → z < hi → bt (options x n (i+1) b) z = 1 → go i x n b z

theorem allGo {i x n b} (hk : i+1 ≤ 47) (e : Nat.land x (wrap x (i+1)) = 0)
    (seg : Segment i x n b 0 144) : Valid (i+1) x n b := by
  intro L S T mx sc ls hb
  subst n
  have hm := missOf mx hk e
  obtain ⟨z,hz,hw⟩ := T.edge (i+1) (mem_Icc.mpr ⟨by omega,hk⟩)
  have F : Frame L S x (i+1) z :=
    ⟨T,mx,by omega,hk,hm,union_subset (ls _ (by omega) le_rfl)
      (insert_subset hz (singleton_subset_iff.mpr hw))⟩
  exact applyGo F hb (seg _ z.val_lt (by omega) z.val_lt (optionsSound F hb))

theorem descTrue {i x n b z}
    (ih : ∀ x n b, tree i x n b = true → Valid i x n b)
    (h : descend (tree i) x n (i+1) b z = true) : go i x n b z := by
  unfold go
  intro w yz a hs
  change (cond (Nat.ble (a*(i+1)) b) (tree i (Nat.lor x yz) (n+a) (b-a*(i+1))) true) = true at h
  rw [Nat.ble_eq_true_of_le hs,cond_true] at h
  exact ih _ _ _ h

theorem treeValid {i} (hi : i ≤ 47) (x n b : ℕ) (h : tree i x n b = true) :
    Valid i x n b := by
  induction i generalizing x n b with
  | zero => simp [tree] at h
  | succ i ih =>
    rw [tree] at h
    specialize ih (by omega)
    cases e : Nat.beq (Nat.land x (wrap x (i+1))) 0
    · rw [e,cond_false] at h
      exact relax (Nat.le_succ i) (ih _ _ _ h)
    · rw [e,cond_true] at h
      rw [Nat.beq_eq] at e
      by_cases hb : i+1 ≤ b
      · rw [Nat.ble_eq_true_of_le hb,cond_true] at h
        apply allGo hi e
        intro j hj _ _ hj'
        have ha := eachSound (by omega : j < 2^8) (by rw [hj']; decide : bt (options x n (i+1) b) j ≠ 0) h
        rw [zero_add] at ha
        exact descTrue ih ha
      · intro L S T mx sc ls hc
        have hm := missOf mx hi e
        obtain ⟨z,hz,hw⟩ := T.edge (i+1) (mem_Icc.mpr ⟨by omega,hi⟩)
        have h' : n+1 ≤ (L (i+1)).card := by
          rw [← sc]
          apply card_lt_card
          refine ⟨ls _ (by omega) le_rfl,fun he => hm ⟨z,he hz,he hw⟩⟩
        have cp := payFresh (L := L) (n := n) (a := 1) (i := i+1)
          (fun s a b => h'.trans (card_le_card (T.down a b hi)))
        rw [one_mul] at cp
        omega
end Stick

namespace Stick
def slice (i x n b lo hi : ℕ) :=
  eachBit (descend (tree i) x n (i+1) b) 8 lo
    (Nat.mod (Nat.shiftRight (options x n (i+1) b) (Nat.mul 8 lo)) (one (hi-lo)))

theorem sliceOK {i x n b lo hi : ℕ} (hk : i ≤ 47)
    (h : slice i x n b lo hi = true) : Segment i x n b lo hi := by
  intro z hz a c hw
  have W : bt (Nat.mod (Nat.shiftRight (options x n (i+1) b) (Nat.mul 8 lo))
      (one (hi-lo))) (z-lo) ≠ 0 := by
    rw [btLimit (by omega),btR,Nat.sub_add_cancel a,hw]; decide
  have e := eachSound (by omega : z-lo < 2^8) W h
  rw [Nat.add_sub_of_le a] at e
  exact descTrue (treeValid hk) e

theorem joinSeg {i x n b l r} (m : ℕ) (a : Segment i x n b l m)
    (c : Segment i x n b m r) : Segment i x n b l r := by
  intro z hz hl hr
  rcases lt_or_ge z m with h|h
  · exact a z hz hl h
  · exact c z hz h hr

theorem nextSeg {i x n b z} (h : go i x n b z) : Segment i x n b z (z+1) := by
  intro j _ a c _
  rwa [show j=z by omega]

theorem fromChild {i x n b z j y m c}
    (test : (let v := Nat.lor (one z) (one ((z+(i+1))%144))
             let a := cond (Nat.beq (bt (Nat.lor x (wrap x (i+1))) z) 0) 2 1
             j ≤ i ∧ Nat.lor x v = y ∧ n+a = m ∧ b-a*(i+1) = c))
    (h : Valid j y m c) : go i x n b z := by
  unfold go
  intro w yz a _
  obtain ⟨p,rfl,rfl,rfl⟩ := test
  exact relax p h
end Stick

namespace Stick
open Finset
theorem directProj (x : ℕ → P) :
    (∑ i ∈ Icc 1 47, (layers x i).card) ≤ ((Icc 1 47).biUnion fun k =>
      ({x k, x k + k} : Finset P) ×ˢ
        ((range k).image fun i : ℕ => (0 : ℕ → P) k + i)).card := by
  let F (i : ℕ) := layers x i ×ˢ ({((i-1 : ℕ) : P)} : Finset P)
  have inj : ∀ i ∈ Icc 1 47, ∀ j ∈ Icc 1 47, ((i-1 : ℕ) : P) = ((j-1 : ℕ) : P) → i = j := by
    intro i hi j hj e
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    obtain ⟨c,d⟩ := mem_Icc.mp hj
    have ee := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i-1 < 144),
      Nat.mod_eq_of_lt (by omega : j-1 < 144)] at ee
    omega
  have h : (↑(Icc 1 47 : Finset ℕ) : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj ne
    refine disjoint_left.mpr fun p h₁ h₂ => ne (inj i hi j hj ?_)
    exact (mem_singleton.mp (mem_product.mp h₁).2).symm.trans
      (mem_singleton.mp (mem_product.mp h₂).2)
  have hc : ((Icc 1 47).biUnion F).card = ∑ i ∈ Icc 1 47, (layers x i).card := by
    rw [card_biUnion h]
    simp [F]
  rw [← hc]
  apply card_le_card
  rintro ⟨p,q⟩ hp
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hp,hq⟩ := mem_product.mp hp
  obtain ⟨k,hk,hp⟩ := mem_biUnion.mp hp
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  obtain ⟨c,d⟩ := mem_Icc.mp hk
  refine mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨a.trans c,d⟩,mem_product.mpr ⟨hp,?_⟩⟩
  exact mem_image.mpr ⟨i-1,mem_range.mpr (by omega), by simpa using (mem_singleton.mp hq).symm⟩
end Stick

namespace Stick
open Finset
def base : Finset P := {0,47}
def seed : ℕ := 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137
theorem seedMask : Mask seed base := by
  have e : seed = Nat.lor (one (0 : P).val) (one (47 : P).val) := by decide +kernel
  rw [e]
  simpa [base] using maskOr (maskOne (0:P)) (maskOne (47:P))

def mirror (L : Levels) : Levels := fun i => (L i).image (fun x => 47-x)
theorem mirrorTower {L} (T : Tower L) : Tower (mirror L) where
  down a b c := image_mono (fun x : P => 47-x) (T.down a b c)
  edge j hj := by
    obtain ⟨w,hw,hw'⟩ := T.edge j hj
    exact ⟨_,mem_image.mpr ⟨_,hw',rfl⟩,mem_image.mpr ⟨w,hw,by abel⟩⟩

theorem mirrorCost (L n i) : charge (mirror L) n i = charge L n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : (mirror L (i+1)).card = (L (i+1)).card :=
      card_image_of_injective _ (fun _ _ eq => sub_right_injective eq)
    rw [charge,charge,ih,e]

theorem baseSize : base.card = 2 := by decide
theorem seedFrame {L : Levels} {z : P} (T : Tower L) (hb : base ⊆ L 47)
    (h : z ∈ L 46) (g : z + (46 : ℕ) ∈ L 46) : Frame L base seed 46 z :=
  ⟨T,seedMask,by decide,by decide,missOf seedMask (by decide) (by decide +kernel),
    union_subset (hb.trans (T.down (by decide) (by decide) le_rfl))
      (insert_subset h (singleton_subset_iff.mpr g))⟩

theorem rootUse (A : Segment 45 seed 2 353 0 1) (B : Segment 45 seed 2 353 2 73)
    {L z} (F : Frame L base seed 46 z) (hb : charge L 2 46 ≤ 353)
    (hz : z.val = 0 ∨ 2 ≤ z.val ∧ z.val < 73) : False := by
  have h := optionsSound F (b := 353) (by rwa [baseSize])
  rw [baseSize] at h
  apply applyGo F (b := 353) (by rwa [baseSize])
  rw [baseSize]
  rcases hz with e|⟨a,c⟩
  · exact A _ z.val_lt (by omega) (by omega) h
  · exact B _ z.val_lt a c h

theorem pickMirror (z : P) (hz : ¬ (z.val = 0 ∨ 2 ≤ z.val ∧ z.val < 73)) :
    (47-(z+(46:ℕ)) : P).val = 0 ∨
    2 ≤ (47-(z+(46:ℕ)) : P).val ∧ (47-(z+(46:ℕ)) : P).val < 73 := by
  have e : (47-(z+(46:ℕ)) : P) = 1-z := by
    have v : (47:P) - (46:ℕ) = 1 := by decide
    rw [← v]; abel
  rw [e]
  by_cases h : z = 0
  · subst z; simp at hz
  let _ : NeZero z := ⟨h⟩
  rw [sub_eq_add_neg,ZMod.val_add,ZMod.val_neg_of_ne_zero,show (1:P).val = 1 by decide]
  have := z.val_lt
  omega

theorem chargeSum (L : Levels) (i : ℕ) : charge L 0 i = ∑ j ∈ Icc 1 i, (L j).card := by
  induction i with
  | zero => simp [charge]
  | succ i ih =>
    have e : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by ext; simp; omega
    rw [charge,ih,e,sum_insert (by simp),Nat.sub_zero,add_comm]

theorem finish (A : Segment 45 seed 2 353 0 1) (B : Segment 45 seed 2 353 2 73)
    (L : Levels) (T : Tower L) (hb : base ⊆ L 47) :
    448 ≤ ∑ j ∈ Icc 1 47, (L j).card := by
  rw [← chargeSum]
  by_contra! h
  have eq := payFresh (L := L) (n := 0) (a := 2) (i := 47)
    (fun s a b => baseSize.ge.trans (card_le_card (hb.trans (T.down a b le_rfl))))
  rw [zero_add] at eq
  have hc : charge L 2 46 ≤ 353 := (chargeMono L 2 (by decide : 46 ≤ 47)).trans (by omega)
  obtain ⟨z,hz,gz⟩ := T.edge 46 (by decide)
  by_cases e : z.val = 0 ∨ 2 ≤ z.val ∧ z.val < 73
  · exact rootUse A B (seedFrame T hb hz gz) hc e
  have hm : base ⊆ mirror L 47 := by
    unfold base
    apply insert_subset
    · exact mem_image.mpr ⟨47,hb (by simp [base]),by simp⟩
    · exact singleton_subset_iff.mpr (mem_image.mpr ⟨0,hb (by simp [base]),by simp⟩)
  refine rootUse A B (seedFrame (mirrorTower T) hm ?_ ?_) (by rwa [mirrorCost]) (pickMirror z e)
  · exact mem_image.mpr ⟨_,gz,rfl⟩
  · exact mem_image.mpr ⟨z,hz,by change 47-z = 47-(z+(46:ℕ))+(46:ℕ); abel⟩
end Stick

open Stick Finset
theorem Stick.solved (A : Segment 45 seed 2 353 0 1) (B : Segment 45 seed 2 353 2 73) :
    OMA.R_minimum_matchsticks_for_consecutive_squares_R2.H1 := by
  unfold OMA.R_minimum_matchsticks_for_consecutive_squares_R2.H1
  intro D x hx
  have sub : base ⊆ layers x 47 := by
    intro p hp
    apply mem_biUnion.mpr
    refine ⟨47,by decide,?_⟩
    simpa [hx,base] using hp
  exact (finish A B _ (layers_tower x) sub).trans (directProj x)

namespace Stick
theorem sh0 : slice 42 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719082844094465 5 218 0 3 = true := by decide +kernel
theorem sh1 : slice 42 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719082844094465 5 218 3 4 = true := by decide +kernel
theorem sh2 : slice 38 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719087139061761 6 175 0 8 = true := by decide +kernel
theorem sh3 : slice 38 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719087139061761 6 175 8 44 = true := by decide +kernel
theorem sh4 : slice 38 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719087139061761 6 175 44 144 = true := by decide +kernel
theorem v393 : Valid 39 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719087139061761 6 175 :=
  allGo (by decide) (by decide +kernel) (joinSeg 8 (sliceOK (by decide) sh2) (joinSeg 44 (sliceOK (by decide) sh3) (sliceOK (by decide) sh4)))
theorem br393 : go 42 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719082844094465 5 218 4 := fromChild (j := 39) (y := 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719087139061761) (m := 6) (c := 175) (by decide +kernel) v393
theorem sh5 : slice 42 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719082844094465 5 218 5 44 = true := by decide +kernel
theorem sh6 : slice 38 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432719357757986784661425707062360068738217490615008211669122412041853431464844324653731248250973129174911077580801 6 175 0 105 = true := by decide +kernel
theorem sh7 : slice 38 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432719357757986784661425707062360068738217490615008211669122412041853431464844324653731248250973129174911077580801 6 175 105 144 = true := by decide +kernel
theorem v1154 : Valid 39 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432719357757986784661425707062360068738217490615008211669122412041853431464844324653731248250973129174911077580801 6 175 :=
  allGo (by decide) (by decide +kernel) (joinSeg 105 (sliceOK (by decide) sh6) (sliceOK (by decide) sh7))
theorem br1154 : go 42 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719082844094465 5 218 44 := fromChild (j := 39) (y := 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432719357757986784661425707062360068738217490615008211669122412041853431464844324653731248250973129174911077580801) (m := 6) (c := 175) (by decide +kernel) v1154
theorem sh8 : slice 42 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719082844094465 5 218 45 144 = true := by decide +kernel
theorem v4 : Valid 43 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719082844094465 5 218 :=
  allGo (by decide) (by decide +kernel) (joinSeg 5 (joinSeg 3 (sliceOK (by decide) sh0) (joinSeg 4 (sliceOK (by decide) sh1) (nextSeg br393))) (joinSeg 44 (sliceOK (by decide) sh5) (joinSeg 45 (nextSeg br1154) (sliceOK (by decide) sh8))))
theorem br4 : go 43 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 0 := fromChild (j := 43) (y := 154517671322433273522818643347844432250476045126585045926569289840373985937056937674746380480803299719082844094465) (m := 5) (c := 218) (by decide +kernel) v4
theorem sh9 : slice 43 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 1 2 = true := by decide +kernel
theorem sh10 : slice 41 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097941505 5 218 0 5 = true := by decide +kernel
theorem sh11 : slice 41 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097941505 5 218 5 46 = true := by decide +kernel
theorem sh12 : slice 41 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097941505 5 218 46 144 = true := by decide +kernel
theorem v1854 : Valid 42 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097941505 5 218 :=
  allGo (by decide) (by decide +kernel) (joinSeg 5 (sliceOK (by decide) sh10) (joinSeg 46 (sliceOK (by decide) sh11) (sliceOK (by decide) sh12)))
theorem br1854 : go 43 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 2 := fromChild (j := 42) (y := 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097941505) (m := 5) (c := 218) (by decide +kernel) v1854
theorem sh13 : slice 40 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580114653185 5 218 0 3 = true := by decide +kernel
theorem sh14 : slice 40 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580114653185 5 218 3 5 = true := by decide +kernel
theorem sh15 : slice 40 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580114653185 5 218 5 6 = true := by decide +kernel
theorem sh16 : slice 37 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087560055091363841 6 177 0 19 = true := by decide +kernel
theorem sh17 : slice 37 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087560055091363841 6 177 19 144 = true := by decide +kernel
theorem v3275 : Valid 38 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087560055091363841 6 177 :=
  allGo (by decide) (by decide +kernel) (joinSeg 19 (sliceOK (by decide) sh16) (sliceOK (by decide) sh17))
theorem br3275 : go 40 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580114653185 5 218 6 := fromChild (j := 38) (y := 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087560055091363841) (m := 6) (c := 177) (by decide +kernel) v3275
theorem sh18 : slice 40 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580114653185 5 218 7 45 = true := by decide +kernel
theorem sh19 : slice 40 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580114653185 5 218 45 46 = true := by decide +kernel
theorem sh20 : slice 40 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580114653185 5 218 46 120 = true := by decide +kernel
theorem sh21 : slice 40 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580114653185 5 218 120 144 = true := by decide +kernel
theorem v2496 : Valid 41 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580114653185 5 218 :=
  allGo (by decide) (by decide +kernel) (joinSeg 7 (joinSeg 5 (joinSeg 3 (sliceOK (by decide) sh13) (sliceOK (by decide) sh14)) (joinSeg 6 (sliceOK (by decide) sh15) (nextSeg br3275))) (joinSeg 46 (joinSeg 45 (sliceOK (by decide) sh18) (sliceOK (by decide) sh19)) (joinSeg 120 (sliceOK (by decide) sh20) (sliceOK (by decide) sh21))))
theorem br2496 : go 43 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 3 := fromChild (j := 41) (y := 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580114653185) (m := 5) (c := 218) (by decide +kernel) v2496
theorem sh22 : slice 43 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 4 21 = true := by decide +kernel
theorem sh23 : slice 43 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 21 43 = true := by decide +kernel
theorem sh24 : slice 43 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 43 45 = true := by decide +kernel
theorem sh25 : slice 40 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296380239902583344789315060191401313711665499811240915193214861391046960737463558488073101334050672304437689858392065 5 218 0 6 = true := by decide +kernel
theorem sh26 : slice 40 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296380239902583344789315060191401313711665499811240915193214861391046960737463558488073101334050672304437689858392065 5 218 6 21 = true := by decide +kernel
theorem sh27 : slice 40 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296380239902583344789315060191401313711665499811240915193214861391046960737463558488073101334050672304437689858392065 5 218 21 47 = true := by decide +kernel
theorem sh28 : slice 40 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296380239902583344789315060191401313711665499811240915193214861391046960737463558488073101334050672304437689858392065 5 218 47 144 = true := by decide +kernel
theorem v5679 : Valid 41 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296380239902583344789315060191401313711665499811240915193214861391046960737463558488073101334050672304437689858392065 5 218 :=
  allGo (by decide) (by decide +kernel) (joinSeg 21 (joinSeg 6 (sliceOK (by decide) sh25) (sliceOK (by decide) sh26)) (joinSeg 47 (sliceOK (by decide) sh27) (sliceOK (by decide) sh28)))
theorem br5679 : go 43 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 45 := fromChild (j := 41) (y := 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296380239902583344789315060191401313711665499811240915193214861391046960737463558488073101334050672304437689858392065) (m := 5) (c := 218) (by decide +kernel) v5679
theorem sh29 : slice 43 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 46 100 = true := by decide +kernel
theorem sh30 : slice 43 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 100 140 = true := by decide +kernel
theorem sh31 : slice 43 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 140 144 = true := by decide +kernel
theorem v3 : Valid 44 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969 4 262 :=
  allGo (by decide) (by decide +kernel) (joinSeg 21 (joinSeg 2 (joinSeg 1 (nextSeg br4) (sliceOK (by decide) sh9)) (joinSeg 3 (nextSeg br1854) (joinSeg 4 (nextSeg br2496) (sliceOK (by decide) sh22)))) (joinSeg 46 (joinSeg 43 (sliceOK (by decide) sh23) (joinSeg 45 (sliceOK (by decide) sh24) (nextSeg br5679))) (joinSeg 100 (sliceOK (by decide) sh29) (joinSeg 140 (sliceOK (by decide) sh30) (sliceOK (by decide) sh31)))))
theorem br3 : go 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 0 := fromChild (j := 44) (y := 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097875969) (m := 4) (c := 262) (by decide +kernel) v3
theorem sh32 : slice 41 154515322779850499689590753867247642913448669444036137606698582549402453728031823066302916781804914950379812159745 5 218 0 33 = true := by decide +kernel
theorem sh33 : slice 41 154515322779850499689590753867247642913448669444036137606698582549402453728031823066302916781804914950379812159745 5 218 33 144 = true := by decide +kernel
theorem v7563 : Valid 42 154515322779850499689590753867247642913448669444036137606698582549402453728031823066302916781804914950379812159745 5 218 :=
  allGo (by decide) (by decide +kernel) (joinSeg 33 (sliceOK (by decide) sh32) (sliceOK (by decide) sh33))
theorem br7563 : go 43 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065941249 4 262 0 := fromChild (j := 42) (y := 154515322779850499689590753867247642913448669444036137606698582549402453728031823066302916781804914950379812159745) (m := 5) (c := 218) (by decide +kernel) v7563
theorem sh34 : slice 43 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065941249 4 262 1 3 = true := by decide +kernel
theorem sh35 : slice 41 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877082718465 5 218 0 34 = true := by decide +kernel
theorem sh36 : slice 41 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877082718465 5 218 34 144 = true := by decide +kernel
theorem v8363 : Valid 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877082718465 5 218 :=
  allGo (by decide) (by decide +kernel) (joinSeg 34 (sliceOK (by decide) sh35) (sliceOK (by decide) sh36))
theorem br8363 : go 43 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065941249 4 262 3 := fromChild (j := 42) (y := 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877082718465) (m := 5) (c := 218) (by decide +kernel) v8363
theorem sh37 : slice 43 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065941249 4 262 4 119 = true := by decide +kernel
theorem sh38 : slice 43 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065941249 4 262 119 144 = true := by decide +kernel
theorem v7562 : Valid 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065941249 4 262 :=
  allGo (by decide) (by decide +kernel) (joinSeg 3 (joinSeg 1 (nextSeg br7563) (sliceOK (by decide) sh34)) (joinSeg 4 (nextSeg br8363) (joinSeg 119 (sliceOK (by decide) sh37) (sliceOK (by decide) sh38))))
theorem br7562 : go 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 1 := fromChild (j := 44) (y := 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065941249) (m := 4) (c := 262) (by decide +kernel) v7562
theorem sh39 : slice 38 154515313641831935650535687556042978336731542475105111732905645753378171114571225643195019686911047245552255303681 6 177 0 43 = true := by decide +kernel
theorem sh40 : slice 38 154515313641831935650535687556042978336731542475105111732905645753378171114571225643195019686911047245552255303681 6 177 43 144 = true := by decide +kernel
theorem v9261 : Valid 39 154515313641831935650535687556042978336731542475105111732905645753378171114571225643195019686911047245552255303681 6 177 :=
  allGo (by decide) (by decide +kernel) (joinSeg 43 (sliceOK (by decide) sh39) (sliceOK (by decide) sh40))
theorem br9261 : go 41 154515313641691951604149574792883138194196014707722508889328480157446921795760988651246259627824742402222779858945 5 219 0 := fromChild (j := 39) (y := 154515313641831935650535687556042978336731542475105111732905645753378171114571225643195019686911047245552255303681) (m := 6) (c := 177) (by decide +kernel) v9261
theorem sh41 : slice 41 154515313641691951604149574792883138194196014707722508889328480157446921795760988651246259627824742402222779858945 5 219 1 4 = true := by decide +kernel
theorem sh42 : slice 41 154515313641691951604149574792883138194196014707722508889328480157446921795760988651246259627824742402222779858945 5 219 4 7 = true := by decide +kernel
theorem sh43 : slice 41 154515313641691951604149574792883138194196014707722508889328480157446921795760988651246259627824742402222779858945 5 219 7 102 = true := by decide +kernel
theorem sh44 : slice 41 154515313641691951604149574792883138194196014707722508889328480157446921795760988651246259627824742402222779858945 5 219 102 144 = true := by decide +kernel
theorem v9260 : Valid 42 154515313641691951604149574792883138194196014707722508889328480157446921795760988651246259627824742402222779858945 5 219 :=
  allGo (by decide) (by decide +kernel) (joinSeg 4 (joinSeg 1 (nextSeg br9261) (sliceOK (by decide) sh41)) (joinSeg 7 (sliceOK (by decide) sh42) (joinSeg 102 (sliceOK (by decide) sh43) (sliceOK (by decide) sh44))))
theorem br9260 : go 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 0 := fromChild (j := 42) (y := 154515313641691951604149574792883138194196014707722508889328480157446921795760988651246259627824742402222779858945) (m := 5) (c := 219) (by decide +kernel) v9260
theorem sh45 : slice 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 1 2 = true := by decide +kernel
theorem sh46 : slice 41 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097941505 5 219 0 5 = true := by decide +kernel
theorem sh47 : slice 41 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097941505 5 219 5 45 = true := by decide +kernel
theorem sh48 : slice 41 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097941505 5 219 45 144 = true := by decide +kernel
theorem v10888 : Valid 42 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097941505 5 219 :=
  allGo (by decide) (by decide +kernel) (joinSeg 5 (sliceOK (by decide) sh46) (joinSeg 45 (sliceOK (by decide) sh47) (sliceOK (by decide) sh48)))
theorem br10888 : go 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 2 := fromChild (j := 42) (y := 154517662148438809562532596904560851042128281940325089253444794890018628389365433320807148200729087278580097941505) (m := 5) (c := 219) (by decide +kernel) v10888
theorem sh49 : slice 41 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877082783745 5 219 0 34 = true := by decide +kernel
theorem sh50 : slice 41 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877082783745 5 219 34 144 = true := by decide +kernel
theorem v11653 : Valid 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877082783745 5 219 :=
  allGo (by decide) (by decide +kernel) (joinSeg 34 (sliceOK (by decide) sh49) (sliceOK (by decide) sh50))
theorem br11653 : go 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 3 := fromChild (j := 42) (y := 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877082783745) (m := 5) (c := 219) (by decide +kernel) v11653
theorem sh51 : slice 39 154515313605856582541985903176945154830657685663117519225931810902156202622991921200613484345711508388175616737281 6 178 0 33 = true := by decide +kernel
theorem sh52 : slice 39 154515313605856582541985903176945154830657685663117519225931810902156202622991921200613484345711508388175616737281 6 178 33 144 = true := by decide +kernel
theorem v12195 : Valid 40 154515313605856582541985903176945154830657685663117519225931810902156202622991921200613484345711508388175616737281 6 178 :=
  allGo (by decide) (by decide +kernel) (joinSeg 33 (sliceOK (by decide) sh51) (sliceOK (by decide) sh52))
theorem br12195 : go 40 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509881360973825 5 219 0 := fromChild (j := 40) (y := 154515313605856582541985903176945154830657685663117519225931810902156202622991921200613484345711508388175616737281) (m := 6) (c := 178) (by decide +kernel) v12195
theorem sh53 : slice 40 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509881360973825 5 219 1 5 = true := by decide +kernel
theorem sh54 : slice 40 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509881360973825 5 219 5 6 = true := by decide +kernel
theorem sh55 : slice 38 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702791356337684481 6 178 0 43 = true := by decide +kernel
theorem sh56 : slice 38 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702791356337684481 6 178 43 144 = true := by decide +kernel
theorem v13191 : Valid 39 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702791356337684481 6 178 :=
  allGo (by decide) (by decide +kernel) (joinSeg 43 (sliceOK (by decide) sh55) (sliceOK (by decide) sh56))
theorem br13191 : go 40 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509881360973825 5 219 6 := fromChild (j := 39) (y := 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702791356337684481) (m := 6) (c := 178) (by decide +kernel) v13191
theorem sh57 : slice 40 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509881360973825 5 219 7 72 = true := by decide +kernel
theorem sh58 : slice 40 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509881360973825 5 219 72 111 = true := by decide +kernel
theorem sh59 : slice 40 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509881360973825 5 219 111 144 = true := by decide +kernel
theorem v12194 : Valid 41 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509881360973825 5 219 :=
  allGo (by decide) (by decide +kernel) (joinSeg 6 (joinSeg 1 (nextSeg br12195) (joinSeg 5 (sliceOK (by decide) sh53) (sliceOK (by decide) sh54))) (joinSeg 72 (joinSeg 7 (nextSeg br13191) (sliceOK (by decide) sh57)) (joinSeg 111 (sliceOK (by decide) sh58) (sliceOK (by decide) sh59))))
theorem br12194 : go 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 4 := fromChild (j := 41) (y := 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509881360973825) (m := 5) (c := 219) (by decide +kernel) v12194
theorem sh60 : slice 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 5 34 = true := by decide +kernel
theorem sh61 : slice 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 34 42 = true := by decide +kernel
theorem sh62 : slice 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 42 46 = true := by decide +kernel
theorem sh63 : slice 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 46 65 = true := by decide +kernel
theorem sh64 : slice 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 65 103 = true := by decide +kernel
theorem sh65 : slice 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 103 106 = true := by decide +kernel
theorem sh66 : slice 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 106 112 = true := by decide +kernel
theorem sh67 : slice 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 112 142 = true := by decide +kernel
theorem sh68 : slice 42 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 142 144 = true := by decide +kernel
theorem v9259 : Valid 43 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529 4 262 :=
  allGo (by decide) (by decide +kernel) (joinSeg 42 (joinSeg 3 (joinSeg 1 (nextSeg br9260) (joinSeg 2 (sliceOK (by decide) sh45) (nextSeg br10888))) (joinSeg 5 (joinSeg 4 (nextSeg br11653) (nextSeg br12194)) (joinSeg 34 (sliceOK (by decide) sh60) (sliceOK (by decide) sh61)))) (joinSeg 103 (joinSeg 46 (sliceOK (by decide) sh62) (joinSeg 65 (sliceOK (by decide) sh63) (sliceOK (by decide) sh64))) (joinSeg 112 (joinSeg 106 (sliceOK (by decide) sh65) (sliceOK (by decide) sh66)) (joinSeg 142 (sliceOK (by decide) sh67) (sliceOK (by decide) sh68)))))
theorem br9259 : go 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 2 := fromChild (j := 43) (y := 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877066006529) (m := 4) (c := 262) (by decide +kernel) v9259
theorem sh69 : slice 41 39556521510000335248008344807567577866784840176723222848881867491844768867677550930126629939386646343316505073025025 5 217 0 6 = true := by decide +kernel
theorem sh70 : slice 41 39556521510000335248008344807567577866784840176723222848881867491844768867677550930126629939386646343316505073025025 5 217 6 112 = true := by decide +kernel
theorem sh71 : slice 41 39556521510000335248008344807567577866784840176723222848881867491844768867677550930126629939386646343316505073025025 5 217 112 144 = true := by decide +kernel
theorem v17049 : Valid 42 39556521510000335248008344807567577866784840176723222848881867491844768867677550930126629939386646343316505073025025 5 217 :=
  allGo (by decide) (by decide +kernel) (joinSeg 6 (sliceOK (by decide) sh69) (joinSeg 112 (sliceOK (by decide) sh70) (sliceOK (by decide) sh71)))
theorem br17049 : go 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 3 := fromChild (j := 42) (y := 39556521510000335248008344807567577866784840176723222848881867491844768867677550930126629939386646343316505073025025) (m := 5) (c := 217) (by decide +kernel) v17049
theorem sh72 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 4 6 = true := by decide +kernel
theorem sh73 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 6 11 = true := by decide +kernel
theorem sh74 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 11 35 = true := by decide +kernel
theorem sh75 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 35 39 = true := by decide +kernel
theorem sh76 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 39 42 = true := by decide +kernel
theorem sh77 : slice 43 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432717000041549530914297883901639538335377879513581949519704375396457791026937942683297312330986836809034774872065 5 217 0 46 = true := by decide +kernel
theorem sh78 : slice 43 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432717000041549530914297883901639538335377879513581949519704375396457791026937942683297312330986836809034774872065 5 217 46 144 = true := by decide +kernel
theorem v19275 : Valid 44 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432717000041549530914297883901639538335377879513581949519704375396457791026937942683297312330986836809034774872065 5 217 :=
  allGo (by decide) (by decide +kernel) (joinSeg 46 (sliceOK (by decide) sh77) (sliceOK (by decide) sh78))
theorem br19275 : go 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 42 := fromChild (j := 44) (y := 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432717000041549530914297883901639538335377879513581949519704375396457791026937942683297312330986836809034774872065) (m := 5) (c := 217) (by decide +kernel) v19275
theorem sh79 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 43 44 = true := by decide +kernel
theorem sh80 : slice 40 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296380237563214756479442118348364000503536820198744626241568115178706344562802224877818597102631748132109489572675585 5 217 0 44 = true := by decide +kernel
theorem sh81 : slice 40 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296380237563214756479442118348364000503536820198744626241568115178706344562802224877818597102631748132109489572675585 5 217 44 144 = true := by decide +kernel
theorem v19815 : Valid 41 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296380237563214756479442118348364000503536820198744626241568115178706344562802224877818597102631748132109489572675585 5 217 :=
  allGo (by decide) (by decide +kernel) (joinSeg 44 (sliceOK (by decide) sh80) (sliceOK (by decide) sh81))
theorem br19815 : go 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 44 := fromChild (j := 41) (y := 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296380237563214756479442118348364000503536820198744626241568115178706344562802224877818597102631748132109489572675585) (m := 5) (c := 217) (by decide +kernel) v19815
theorem sh82 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 45 46 = true := by decide +kernel
theorem sh83 : slice 42 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449087264455604145097377737646619437874981645149730829396331619828957107382496376565064127546380410441927142248808449 4 262 0 4 = true := by decide +kernel
theorem sh84 : slice 42 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449087264455604145097377737646619437874981645149730829396331619828957107382496376565064127546380410441927142248808449 4 262 4 8 = true := by decide +kernel
theorem sh85 : slice 42 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449087264455604145097377737646619437874981645149730829396331619828957107382496376565064127546380410441927142248808449 4 262 8 46 = true := by decide +kernel
theorem sh86 : slice 42 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449087264455604145097377737646619437874981645149730829396331619828957107382496376565064127546380410441927142248808449 4 262 46 48 = true := by decide +kernel
theorem sh87 : slice 42 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449087264455604145097377737646619437874981645149730829396331619828957107382496376565064127546380410441927142248808449 4 262 48 91 = true := by decide +kernel
theorem sh88 : slice 42 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449087264455604145097377737646619437874981645149730829396331619828957107382496376565064127546380410441927142248808449 4 262 91 144 = true := by decide +kernel
theorem v20578 : Valid 43 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449087264455604145097377737646619437874981645149730829396331619828957107382496376565064127546380410441927142248808449 4 262 :=
  allGo (by decide) (by decide +kernel) (joinSeg 46 (joinSeg 4 (sliceOK (by decide) sh83) (joinSeg 8 (sliceOK (by decide) sh84) (sliceOK (by decide) sh85))) (joinSeg 48 (sliceOK (by decide) sh86) (joinSeg 91 (sliceOK (by decide) sh87) (sliceOK (by decide) sh88))))
theorem br20578 : go 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 46 := fromChild (j := 43) (y := 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449087264455604145097377737646619437874981645149730829396331619828957107382496376565064127546380410441927142248808449) (m := 4) (c := 262) (by decide +kernel) v20578
theorem sh89 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 47 72 = true := by decide +kernel
theorem sh90 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 72 99 = true := by decide +kernel
theorem sh91 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 99 102 = true := by decide +kernel
theorem sh92 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 102 105 = true := by decide +kernel
theorem sh93 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 105 108 = true := by decide +kernel
theorem sh94 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 108 112 = true := by decide +kernel
theorem sh95 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 112 121 = true := by decide +kernel
theorem sh96 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 121 142 = true := by decide +kernel
theorem sh97 : slice 44 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 142 144 = true := by decide +kernel
theorem v2 : Valid 45 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993 3 307 :=
  allGo (by decide) (by decide +kernel) (joinSeg 44 (joinSeg 6 (joinSeg 2 (joinSeg 1 (nextSeg br3) (nextSeg br7562)) (joinSeg 3 (nextSeg br9259) (joinSeg 4 (nextSeg br17049) (sliceOK (by decide) sh72)))) (joinSeg 39 (joinSeg 11 (sliceOK (by decide) sh73) (joinSeg 35 (sliceOK (by decide) sh74) (sliceOK (by decide) sh75))) (joinSeg 42 (sliceOK (by decide) sh76) (joinSeg 43 (nextSeg br19275) (sliceOK (by decide) sh79))))) (joinSeg 102 (joinSeg 47 (joinSeg 45 (nextSeg br19815) (joinSeg 46 (sliceOK (by decide) sh82) (nextSeg br20578))) (joinSeg 72 (sliceOK (by decide) sh89) (joinSeg 99 (sliceOK (by decide) sh90) (sliceOK (by decide) sh91)))) (joinSeg 112 (joinSeg 105 (sliceOK (by decide) sh92) (joinSeg 108 (sliceOK (by decide) sh93) (sliceOK (by decide) sh94))) (joinSeg 121 (sliceOK (by decide) sh95) (joinSeg 142 (sliceOK (by decide) sh96) (sliceOK (by decide) sh97))))))
theorem br2 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 0 := fromChild (j := 45) (y := 154515313605856035729304707423964061705100906257776180933574087599047096180340318712363684501730702509877065940993) (m := 3) (c := 307) (by decide +kernel) v2
theorem start0 : Segment 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 0 1 :=
  (nextSeg br2)
theorem sh98 : slice 43 39555920283099145146702005100534799796505832001990702318994966425356056622167121590365103232443059842528528880959489 4 261 0 2 = true := by decide +kernel
theorem sh99 : slice 43 39555920283099145146702005100534799796505832001990702318994966425356056622167121590365103232443059842528528880959489 4 261 2 4 = true := by decide +kernel
theorem sh100 : slice 41 39555920283099145146702005100534799796505832001990702318994966425356056622167121590365103232443059842528533175926785 5 217 0 106 = true := by decide +kernel
theorem sh101 : slice 41 39555920283099145146702005100534799796505832001990702318994966425356056622167121590365103232443059842528533175926785 5 217 106 144 = true := by decide +kernel
theorem v25284 : Valid 42 39555920283099145146702005100534799796505832001990702318994966425356056622167121590365103232443059842528533175926785 5 217 :=
  allGo (by decide) (by decide +kernel) (joinSeg 106 (sliceOK (by decide) sh100) (sliceOK (by decide) sh101))
theorem br25284 : go 43 39555920283099145146702005100534799796505832001990702318994966425356056622167121590365103232443059842528528880959489 4 261 4 := fromChild (j := 42) (y := 39555920283099145146702005100534799796505832001990702318994966425356056622167121590365103232443059842528533175926785) (m := 5) (c := 217) (by decide +kernel) v25284
theorem sh102 : slice 43 39555920283099145146702005100534799796505832001990702318994966425356056622167121590365103232443059842528528880959489 4 261 5 144 = true := by decide +kernel
theorem v24820 : Valid 44 39555920283099145146702005100534799796505832001990702318994966425356056622167121590365103232443059842528528880959489 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 4 (joinSeg 2 (sliceOK (by decide) sh98) (sliceOK (by decide) sh99)) (joinSeg 5 (nextSeg br25284) (sliceOK (by decide) sh102)))
theorem br24820 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 2 := fromChild (j := 44) (y := 39555920283099145146702005100534799796505832001990702318994966425356056622167121590365103232443059842528528880959489) (m := 4) (c := 261) (by decide +kernel) v24820
theorem sh103 : slice 44 10087067500363691344277857230637156320091839345970679602645809784508015108353955827501002998228096548248218666425909249 4 261 0 2 = true := by decide +kernel
theorem sh104 : slice 44 10087067500363691344277857230637156320091839345970679602645809784508015108353955827501002998228096548248218666425909249 4 261 2 4 = true := by decide +kernel
theorem sh105 : slice 44 10087067500363691344277857230637156320091839345970679602645809784508015108353955827501002998228096548248218666425909249 4 261 4 47 = true := by decide +kernel
theorem sh106 : slice 44 10087067500363691344277857230637156320091839345970679602645809784508015108353955827501002998228096548248218666425909249 4 261 47 144 = true := by decide +kernel
theorem v25950 : Valid 45 10087067500363691344277857230637156320091839345970679602645809784508015108353955827501002998228096548248218666425909249 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 4 (joinSeg 2 (sliceOK (by decide) sh103) (sliceOK (by decide) sh104)) (joinSeg 47 (sliceOK (by decide) sh105) (sliceOK (by decide) sh106)))
theorem br25950 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 3 := fromChild (j := 45) (y := 10087067500363691344277857230637156320091839345970679602645809784508015108353955827501002998228096548248218666425909249) (m := 4) (c := 261) (by decide +kernel) v25950
theorem sh107 : slice 44 2582250032000995294321853594968012265515697218921955038086310403213668732351691864540624304117115389580104893877933047809 4 261 0 5 = true := by decide +kernel
theorem sh108 : slice 44 2582250032000995294321853594968012265515697218921955038086310403213668732351691864540624304117115389580104893877933047809 4 261 5 144 = true := by decide +kernel
theorem v26879 : Valid 45 2582250032000995294321853594968012265515697218921955038086310403213668732351691864540624304117115389580104893877933047809 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 5 (sliceOK (by decide) sh107) (sliceOK (by decide) sh108))
theorem br26879 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 4 := fromChild (j := 45) (y := 2582250032000995294321853594968012265515697218921955038086310403213668732351691864540624304117115389580104893877933047809) (m := 4) (c := 261) (by decide +kernel) v26879
theorem sh109 : slice 44 661055968944162685656581242455736040219590674390373950809904446321078812346646196495100189390552262405735413748023760519169 4 261 0 104 = true := by decide +kernel
theorem sh110 : slice 44 661055968944162685656581242455736040219590674390373950809904446321078812346646196495100189390552262405735413748023760519169 4 261 104 144 = true := by decide +kernel
theorem v27478 : Valid 45 661055968944162685656581242455736040219590674390373950809904446321078812346646196495100189390552262405735413748023760519169 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 104 (sliceOK (by decide) sh109) (sliceOK (by decide) sh110))
theorem br27478 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 5 := fromChild (j := 45) (y := 661055968944162685656581242455736040219590674390373950809904446321078812346646196495100189390552262405735413748023760519169) (m := 4) (c := 261) (by decide +kernel) v27478
theorem sh111 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 6 7 = true := by decide +kernel
theorem sh112 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 7 8 = true := by decide +kernel
theorem sh113 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 8 10 = true := by decide +kernel
theorem sh114 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 10 14 = true := by decide +kernel
theorem sh115 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 14 25 = true := by decide +kernel
theorem sh116 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 25 31 = true := by decide +kernel
theorem sh117 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 31 32 = true := by decide +kernel
theorem sh118 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 32 33 = true := by decide +kernel
theorem sh119 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 33 34 = true := by decide +kernel
theorem sh120 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 34 35 = true := by decide +kernel
theorem sh121 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 35 36 = true := by decide +kernel
theorem sh122 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 36 37 = true := by decide +kernel
theorem sh123 : slice 44 76545051729020975577310162521900618820659871603466655644272117978380005723696097587725338426725489192243057179582767202355734980994038651567925329622651756889359303726301441946976573661077241843417089 4 261 0 136 = true := by decide +kernel
theorem sh124 : slice 44 76545051729020975577310162521900618820659871603466655644272117978380005723696097587725338426725489192243057179582767202355734980994038651567925329622651756889359303726301441946976573661077241843417089 4 261 136 144 = true := by decide +kernel
theorem v31239 : Valid 45 76545051729020975577310162521900618820659871603466655644272117978380005723696097587725338426725489192243057179582767202355734980994038651567925329622651756889359303726301441946976573661077241843417089 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 136 (sliceOK (by decide) sh123) (sliceOK (by decide) sh124))
theorem br31239 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 37 := fromChild (j := 45) (y := 76545051729020975577310162521900618820659871603466655644272117978380005723696097587725338426725489192243057179582767202355734980994038651567925329622651756889359303726301441946976573661077241843417089) (m := 4) (c := 261) (by decide +kernel) v31239
theorem sh125 : slice 44 19595533242629369747791401605606558418088927130487463844933662202465281465266200982457647389149615543400944781898088651375254501487934954610371982763015714376755154454300705709148676085796689184815054849 4 261 0 140 = true := by decide +kernel
theorem sh126 : slice 44 19595533242629369747791401605606558418088927130487463844933662202465281465266200982457647389149615543400944781898088651375254501487934954610371982763015714376755154454300705709148676085796689184815054849 4 261 140 144 = true := by decide +kernel
theorem v31621 : Valid 45 19595533242629369747791401605606558418088927130487463844933662202465281465266200982457647389149615543400944781898088651375254501487934954610371982763015714376755154454300705709148676085796689184815054849 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 140 (sliceOK (by decide) sh125) (sliceOK (by decide) sh126))
theorem br31621 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 38 := fromChild (j := 45) (y := 19595533242629369747791401605606558418088927130487463844933662202465281465266200982457647389149615543400944781898088651375254501487934954610371982763015714376755154454300705709148676085796689184815054849) (m := 4) (c := 261) (by decide +kernel) v31621
theorem sh127 : slice 44 5016456510113118655434598811035278955030765345404790744303017523831112055108147451509157692374209469420828586309835594999637338727264809440064210685711639745062398713001348198112783751192513346585554321409 4 261 0 40 = true := by decide +kernel
theorem sh128 : slice 44 5016456510113118655434598811035278955030765345404790744303017523831112055108147451509157692374209469420828586309835594999637338727264809440064210685711639745062398713001348198112783751192513346585554321409 4 261 40 144 = true := by decide +kernel
theorem v31992 : Valid 45 5016456510113118655434598811035278955030765345404790744303017523831112055108147451509157692374209469420828586309835594999637338727264809440064210685711639745062398713001348198112783751192513346585554321409 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 40 (sliceOK (by decide) sh127) (sliceOK (by decide) sh128))
theorem br31992 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 39 := fromChild (j := 45) (y := 5016456510113118655434598811035278955030765345404790744303017523831112055108147451509157692374209469420828586309835594999637338727264809440064210685711639745062398713001348198112783751192513346585554321409) (m := 4) (c := 261) (by decide +kernel) v31992
theorem sh129 : slice 44 1284212866588958375791257295625031412487875928423626430541572486100764686107685747586344369208549532062042304817461837220154730900526144677716246918640559391600587149701045506253443362978511977641174806560769 4 261 0 78 = true := by decide +kernel
theorem sh130 : slice 44 1284212866588958375791257295625031412487875928423626430541572486100764686107685747586344369208549532062042304817461837220154730900526144677716246918640559391600587149701045506253443362978511977641174806560769 4 261 78 144 = true := by decide +kernel
theorem v32465 : Valid 45 1284212866588958375791257295625031412487875928423626430541572486100764686107685747586344369208549532062042304817461837220154730900526144677716246918640559391600587149701045506253443362978511977641174806560769 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 78 (sliceOK (by decide) sh129) (sliceOK (by decide) sh130))
theorem br32465 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 40 := fromChild (j := 45) (y := 1284212866588958375791257295625031412487875928423626430541572486100764686107685747586344369208549532062042304817461837220154730900526144677716246918640559391600587149701045506253443362978511977641174806560769) (m := 4) (c := 261) (by decide +kernel) v32465
theorem sh131 : slice 44 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432115773140219992374253259858682721039390956419020155081583866614923402640349968418071645172294837056023379836929 4 261 0 17 = true := by decide +kernel
theorem sh132 : slice 44 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432115773140219992374253259858682721039390956419020155081583866614923402640349968418071645172294837056023379836929 4 261 17 42 = true := by decide +kernel
theorem sh133 : slice 44 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432115773140219992374253259858682721039390956419020155081583866614923402640349968418071645172294837056023379836929 4 261 42 72 = true := by decide +kernel
theorem sh134 : slice 44 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432115773140219992374253259858682721039390956419020155081583866614923402640349968418071645172294837056023379836929 4 261 72 144 = true := by decide +kernel
theorem v32907 : Valid 45 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432115773140219992374253259858682721039390956419020155081583866614923402640349968418071645172294837056023379836929 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 42 (joinSeg 17 (sliceOK (by decide) sh131) (sliceOK (by decide) sh132)) (joinSeg 72 (sliceOK (by decide) sh133) (sliceOK (by decide) sh134)))
theorem br32907 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 41 := fromChild (j := 45) (y := 328758493846773344202561867680008041596896237676448366218642556441795759643567551382104158517349432115773140219992374253259858682721039390956419020155081583866614923402640349968418071645172294837056023379836929) (m := 4) (c := 261) (by decide +kernel) v32907
theorem sh135 : slice 44 84162174424773976115855838126082058648805436845170781751972494449099714468753293153818664580441415373545814206504769952759424070348772430438304328968683983849470285004155102292282562911886780706847257258138533889 4 261 0 43 = true := by decide +kernel
theorem sh136 : slice 44 84162174424773976115855838126082058648805436845170781751972494449099714468753293153818664580441415373545814206504769952759424070348772430438304328968683983849470285004155102292282562911886780706847257258138533889 4 261 43 144 = true := by decide +kernel
theorem v33876 : Valid 45 84162174424773976115855838126082058648805436845170781751972494449099714468753293153818664580441415373545814206504769952759424070348772430438304328968683983849470285004155102292282562911886780706847257258138533889 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 43 (sliceOK (by decide) sh135) (sliceOK (by decide) sh136))
theorem br33876 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 42 := fromChild (j := 45) (y := 84162174424773976115855838126082058648805436845170781751972494449099714468753293153818664580441415373545814206504769952759424070348772430438304328968683983849470285004155102292282562911886780706847257258138533889) (m := 4) (c := 261) (by decide +kernel) v33876
theorem sh137 : slice 40 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379638675717990603883565351737454717875586744958340991283714717116648317568549818250457202233179843542059396890625 5 216 0 45 = true := by decide +kernel
theorem sh138 : slice 40 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379638675717990603883565351737454717875586744958340991283714717116648317568549818250457202233179843542059396890625 5 216 45 144 = true := by decide +kernel
theorem v34412 : Valid 41 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379638675717990603883565351737454717875586744958340991283714717116648317568549818250457202233179843542059396890625 5 216 :=
  allGo (by decide) (by decide +kernel) (joinSeg 45 (sliceOK (by decide) sh137) (sliceOK (by decide) sh138))
theorem br34412 : go 44 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379636327175407830050337462256857928538559369275792082963844009825676785359524703642013738534181458773356364955649 4 261 0 := fromChild (j := 41) (y := 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379638675717990603883565351737454717875586744958340991283714717116648317568549818250457202233179843542059396890625) (m := 5) (c := 216) (by decide +kernel) v34412
theorem sh139 : slice 44 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379636327175407830050337462256857928538559369275792082963844009825676785359524703642013738534181458773356364955649 4 261 1 44 = true := by decide +kernel
theorem sh140 : slice 40 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379636336349402294010623508700141509746907132462052039636968504776032142907216207995952970814255671213859111174145 5 216 0 48 = true := by decide +kernel
theorem sh141 : slice 40 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379636336349402294010623508700141509746907132462052039636968504776032142907216207995952970814255671213859111174145 5 216 48 144 = true := by decide +kernel
theorem v35073 : Valid 41 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379636336349402294010623508700141509746907132462052039636968504776032142907216207995952970814255671213859111174145 5 216 :=
  allGo (by decide) (by decide +kernel) (joinSeg 48 (sliceOK (by decide) sh140) (sliceOK (by decide) sh141))
theorem br35073 : go 44 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379636327175407830050337462256857928538559369275792082963844009825676785359524703642013738534181458773356364955649 4 261 44 := fromChild (j := 41) (y := 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379636336349402294010623508700141509746907132462052039636968504776032142907216207995952970814255671213859111174145) (m := 5) (c := 216) (by decide +kernel) v35073
theorem sh142 : slice 44 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379636327175407830050337462256857928538559369275792082963844009825676785359524703642013738534181458773356364955649 4 261 45 144 = true := by decide +kernel
theorem v34411 : Valid 45 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379636327175407830050337462256857928538559369275792082963844009825676785359524703642013738534181458773356364955649 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 44 (joinSeg 1 (nextSeg br34412) (sliceOK (by decide) sh139)) (joinSeg 45 (nextSeg br35073) (sliceOK (by decide) sh142)))
theorem br34411 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 43 := fromChild (j := 45) (y := 21545516652742137885659094560277007014094191832363720128504958578969526904000843047377578132593002296379636327175407830050337462256857928538559369275792082963844009825676785359524703642013738534181458773356364955649) (m := 4) (c := 261) (by decide +kernel) v34411
theorem sh143 : slice 44 5515652263101987298728728207430913795608113109085112352897269396216198887424215820128660001943808587833938807647214591215030315238003201892217551995662582221842446132237870131211024499892087787423682006894502328926209 4 261 0 44 = true := by decide +kernel
theorem sh144 : slice 44 5515652263101987298728728207430913795608113109085112352897269396216198887424215820128660001943808587833938807647214591215030315238003201892217551995662582221842446132237870131211024499892087787423682006894502328926209 4 261 44 144 = true := by decide +kernel
theorem v35624 : Valid 45 5515652263101987298728728207430913795608113109085112352897269396216198887424215820128660001943808587833938807647214591215030315238003201892217551995662582221842446132237870131211024499892087787423682006894502328926209 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 44 (sliceOK (by decide) sh143) (sliceOK (by decide) sh144))
theorem br35624 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 44 := fromChild (j := 45) (y := 5515652263101987298728728207430913795608113109085112352897269396216198887424215820128660001943808587833938807647214591215030315238003201892217551995662582221842446132237870131211024499892087787423682006894502328926209) (m := 4) (c := 261) (by decide +kernel) v35624
theorem sh145 : slice 42 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449086665577245537769904625829067256594039664350680857774764589469759366669194972339911044303135822325907869105389569 4 261 0 7 = true := by decide +kernel
theorem sh146 : slice 42 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449086665577245537769904625829067256594039664350680857774764589469759366669194972339911044303135822325907869105389569 4 261 7 47 = true := by decide +kernel
theorem sh147 : slice 42 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449086665577245537769904625829067256594039664350680857774764589469759366669194972339911044303135822325907869105389569 4 261 47 144 = true := by decide +kernel
theorem v36236 : Valid 43 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449086665577245537769904625829067256594039664350680857774764589469759366669194972339911044303135822325907869105389569 4 261 :=
  allGo (by decide) (by decide +kernel) (joinSeg 7 (sliceOK (by decide) sh145) (joinSeg 47 (sliceOK (by decide) sh146) (sliceOK (by decide) sh147)))
theorem br36236 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 45 := fromChild (j := 43) (y := 1412006979354108748474554421102313931675676955925788762341700965431346915180599249952936960497614998485449086665577245537769904625829067256594039664350680857774764589469759366669194972339911044303135822325907869105389569) (m := 4) (c := 261) (by decide +kernel) v36236
theorem sh148 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 46 47 = true := by decide +kernel
theorem sh149 : slice 44 92537289398950870940028398541361245826297164983552492328825714470508751433275752444915676643171696540742381256801684086576610126124068114963012883029632981540779977372378662949258858421351888147289058713546651612925292183553 3 307 0 7 = true := by decide +kernel
theorem sh150 : slice 44 92537289398950870940028398541361245826297164983552492328825714470508751433275752444915676643171696540742381256801684086576610126124068114963012883029632981540779977372378662949258858421351888147289058713546651612925292183553 3 307 7 48 = true := by decide +kernel
theorem sh151 : slice 44 92537289398950870940028398541361245826297164983552492328825714470508751433275752444915676643171696540742381256801684086576610126124068114963012883029632981540779977372378662949258858421351888147289058713546651612925292183553 3 307 48 93 = true := by decide +kernel
theorem sh152 : slice 44 92537289398950870940028398541361245826297164983552492328825714470508751433275752444915676643171696540742381256801684086576610126124068114963012883029632981540779977372378662949258858421351888147289058713546651612925292183553 3 307 93 144 = true := by decide +kernel
theorem v37370 : Valid 45 92537289398950870940028398541361245826297164983552492328825714470508751433275752444915676643171696540742381256801684086576610126124068114963012883029632981540779977372378662949258858421351888147289058713546651612925292183553 3 307 :=
  allGo (by decide) (by decide +kernel) (joinSeg 48 (joinSeg 7 (sliceOK (by decide) sh149) (sliceOK (by decide) sh150)) (joinSeg 93 (sliceOK (by decide) sh151) (sliceOK (by decide) sh152)))
theorem br37370 : go 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 47 := fromChild (j := 45) (y := 92537289398950870940028398541361245826297164983552492328825714470508751433275752444915676643171696540742381256801684086576610126124068114963012883029632981540779977372378662949258858421351888147289058713546651612925292183553) (m := 3) (c := 307) (by decide +kernel) v37370
theorem sh153 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 48 58 = true := by decide +kernel
theorem sh154 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 58 62 = true := by decide +kernel
theorem sh155 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 62 67 = true := by decide +kernel
theorem sh156 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 67 71 = true := by decide +kernel
theorem sh157 : slice 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 71 73 = true := by decide +kernel
theorem start2 : Segment 45 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587137 2 353 2 73 :=
  (joinSeg 37 (joinSeg 14 (joinSeg 6 (joinSeg 4 (joinSeg 3 (nextSeg br24820) (nextSeg br25950)) (joinSeg 5 (nextSeg br26879) (nextSeg br27478))) (joinSeg 8 (joinSeg 7 (sliceOK (by decide) sh111) (sliceOK (by decide) sh112)) (joinSeg 10 (sliceOK (by decide) sh113) (sliceOK (by decide) sh114)))) (joinSeg 33 (joinSeg 31 (joinSeg 25 (sliceOK (by decide) sh115) (sliceOK (by decide) sh116)) (joinSeg 32 (sliceOK (by decide) sh117) (sliceOK (by decide) sh118))) (joinSeg 35 (joinSeg 34 (sliceOK (by decide) sh119) (sliceOK (by decide) sh120)) (joinSeg 36 (sliceOK (by decide) sh121) (sliceOK (by decide) sh122))))) (joinSeg 45 (joinSeg 41 (joinSeg 39 (joinSeg 38 (nextSeg br31239) (nextSeg br31621)) (joinSeg 40 (nextSeg br31992) (nextSeg br32465))) (joinSeg 43 (joinSeg 42 (nextSeg br32907) (nextSeg br33876)) (joinSeg 44 (nextSeg br34411) (nextSeg br35624)))) (joinSeg 58 (joinSeg 47 (joinSeg 46 (nextSeg br36236) (sliceOK (by decide) sh148)) (joinSeg 48 (nextSeg br37370) (sliceOK (by decide) sh153))) (joinSeg 67 (joinSeg 62 (sliceOK (by decide) sh154) (sliceOK (by decide) sh155)) (joinSeg 71 (sliceOK (by decide) sh156) (sliceOK (by decide) sh157))))))
end Stick

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R2.H1 := by
  exact Stick.solved Stick.start0 Stick.start2
