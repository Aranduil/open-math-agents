import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2_H2_R2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapted from CP016 SunRectangle, using its exact 12..310 adjacent seed.
-- New schedule decoding supports arbitrary changes of orientation, five-bit
-- sites, and numeric reflection representatives. The endpoint/gap table
-- now has two 40-bit fields per level.
-- From a seed rectangle on four sites, add the remaining positions
-- one at a time. The two coordinates are masses in a moving basis.
-- The first coordinate absorbs a divisor gap and the second pays only
-- its projection. Reflection swaps the two roles. Each schedule thus
-- covers a whole band, with neither a period nor individual residues.
--
-- Arithmetic checks use kernel reduction. In the divisor table each
-- successive 40-bit field is the endpoint or the gap. In the schedule
-- each move consists of a site index and a divisor-table index.

open Finset
namespace SunGrid

inductive Idx : ℕ → ℕ → ℕ → Prop where
| nil : Idx 0 0 0
| skip {n c m} : Idx n c m → Idx (n+1) c m
| take {n c m} : Idx n c m → Idx (n+1) (c+1) (2^n ||| m)

def Made (k G m : ℕ) (R B : ℤ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, m.testBit i.val = true → 0 < f i ∧ f i ∣ G) ∧
    (∀ i, m.testBit i.val = false → f i = 0) ∧
    ((∑ i, f i : ℕ) : ℤ) = R ∧ ((∑ i, i.val * f i : ℕ) : ℤ) = B

theorem encode (n : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i < n) :
    ∃ m, Idx n s.card m ∧ ∀ i : ℕ, m.testBit i = true ↔ i ∈ s := by
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by have := hs i hi; omega)
    subst s
    exact ⟨0, Idx.nil, by simp⟩
  | succ n ih =>
    by_cases h : n ∈ s
    · obtain ⟨m,hm,em⟩ := ih (s.erase n) (by
        intro i hi
        obtain ⟨hne,mem⟩ := mem_erase.mp hi
        have := hs i mem
        omega)
      have e : (s.erase n).card + 1 = s.card := card_erase_add_one h
      refine ⟨2^n ||| m,e ▸ Idx.take hm,?_⟩
      intro i
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, em,mem_erase]
      by_cases hin : i = n
      · subst i
        simp [h]
      · simp [hin,Ne.symm hin]
    · obtain ⟨m,hm,em⟩ := ih s (by
        intro i hi
        have hne : i ≠ n := by rintro rfl; exact h hi
        have := hs i hi
        omega)
      exact ⟨m,Idx.skip hm,em⟩

theorem mask {k : ℕ} (s : Finset (Fin k)) :
    ∃ m, Idx k s.card m ∧ ∀ i : Fin k, m.testBit i.val = true ↔ i ∈ s := by
  obtain ⟨m,hm,em⟩ := encode k (s.image Fin.val) (by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact i.isLt)
  rw [card_image_of_injective s Fin.val_injective] at hm
  exact ⟨m,hm,fun i => by rw [em, mem_image]; simp only [Fin.val_inj, exists_eq_right]⟩

end SunGrid

namespace SunGrid

/-- The mass and first moment are integers. Basis directions are doubled positions,
so an initial pair may be centered at a half-integer. -/
def Box (A : ℤ → ℤ → Prop) (p q l h a b : ℤ) : Prop :=
  ∀ R B : ℤ, (q-p)*l ≤ q*R-2*B → q*R-2*B ≤ (q-p)*h →
    (q-p)*a ≤ 2*B-p*R → 2*B-p*R ≤ (q-p)*b → A R B

/-- Every integer from 1 through t lies less than d above some legal coefficient. -/
def Net (F : ℕ) (t d : ℤ) : Prop :=
  ∀ X : ℤ, 1 ≤ X → X ≤ t →
    ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ (c : ℤ) ≤ X ∧ X < c+d

theorem takeCoeff {F : ℕ} {t d W u X : ℤ}
    (net : Net F t d) (td : 0 < t) (last : ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ (c : ℤ) = t)
    (hw : 0 < W) (lo : W*(1+u) ≤ X) (hi : X ≤ W*(t+u+d)) :
    ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ W*u ≤ X-W*c ∧ X-W*c ≤ W*(u+d) := by
  by_cases big : W*(t+u) ≤ X
  · obtain ⟨c,hc,dc,rfl⟩ := last
    exact ⟨c,hc,dc,by linarith, by linarith⟩
  let z := X - W*u
  have h1 : 1 ≤ z / W := (Int.le_ediv_iff_mul_le hw).mpr (by dsimp [z]; linarith)
  have h2 : z / W < t := (Int.ediv_lt_iff_lt_mul hw).mpr (by dsimp [z]; linarith)
  obtain ⟨c,hc,dc,x,y⟩ := net _ h1 h2.le
  have xc := (Int.le_ediv_iff_mul_le hw).mp x
  have yc := (Int.ediv_lt_iff_lt_mul hw).mp y
  dsimp [z] at xc yc
  exact ⟨c,hc,dc,by linarith, by linarith⟩

theorem squeeze {W l h X e a b : ℤ}
    (lo : W*l ≤ X) (hi : X ≤ W*h) (hw : 0 < W)
    (l₀ : a ≤ e*l) (l₁ : a ≤ e*h) (h₀ : e*l ≤ b) (h₁ : e*h ≤ b) :
    W*a ≤ e*X ∧ e*X ≤ W*b := by
  rcases Int.le_total 0 e with he | he
  · constructor
    · linarith only [Int.mul_le_mul_of_nonneg_left l₀ hw.le,
        Int.mul_le_mul_of_nonneg_left lo he]
    · linarith only [Int.mul_le_mul_of_nonneg_left h₁ hw.le,
        Int.mul_le_mul_of_nonneg_left hi he]
  · constructor
    · linarith only [Int.mul_le_mul_of_nonneg_left l₁ hw.le,
        Int.mul_le_mul_of_nonpos_left he hi]
    · linarith only [Int.mul_le_mul_of_nonneg_left h₀ hw.le,
        Int.mul_le_mul_of_nonpos_left he lo]

def Add (A : ℤ → ℤ → Prop) (j : ℤ) (F : ℕ) : ℤ → ℤ → Prop :=
  fun R B => ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ A (R-c) (B-j*c)

/-- Replace the left direction p by twice the new site j. -/
theorem extend {A : ℤ → ℤ → Prop} {p q l h a b j u v w d t : ℤ} {F : ℕ}
    (old : Box A p q l h a b)
    (net : Net F t d) (td : 0 < t) (last : ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ (c : ℤ) = t)
    (pq : p < q) (jq : 2*j < q)
    (left : (q-p)*l ≤ (q-2*j)*u)
    (right : (q-2*j)*(u+d) ≤ (q-p)*h)
    (a₀ : (q-p)*(a-v) ≤ (2*j-p)*u)
    (a₁ : (q-p)*(a-v) ≤ (2*j-p)*(u+d))
    (b₀ : (2*j-p)*u ≤ (q-p)*(b-w))
    (b₁ : (2*j-p)*(u+d) ≤ (q-p)*(b-w)) :
    Box (Add A j F) (2*j) q (1+u) (t+u+d) v w := by
  intro R B x₀ x₁ y₀ y₁
  have hw : 0 < q-2*j := by omega
  have hp : 0 ≤ q-p := by omega
  obtain ⟨c,hc,dc,lo,hi⟩ := takeCoeff net td last hw x₀ x₁
  obtain ⟨s₀,s₁⟩ := squeeze lo hi hw a₀ a₁ b₀ b₁
  refine ⟨c,hc,dc,old _ _ ?_ ?_ ?_ ?_⟩
  · linarith only [left,lo]
  · linarith only [right,hi]
  · apply Int.le_of_mul_le_mul_left _ hw
    linarith only [s₀,Int.mul_le_mul_of_nonneg_left y₀ hp]
  · apply Int.le_of_mul_le_mul_left _ hw
    linarith only [s₁,Int.mul_le_mul_of_nonneg_left y₁ hp]

theorem reverse {A : ℤ → ℤ → Prop} {p q l h a b : ℤ} (old : Box A p q l h a b) :
    Box (fun R B => A R (-B)) (-q) (-p) a b l h := by
  intro R B x₀ x₁ y₀ y₁
  exact old _ _ (by linarith) (by linarith) (by linarith) (by linarith)

theorem none {k G : ℕ} : Made k G 0 0 0 := by
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩ <;> simp

theorem put {k G m j : ℕ} {R B : ℤ}
    (hj : j < k) (free : m.testBit j = false)
    (add : Add (Made k G m) j G R B) : Made k G (2^j ||| m) R B := by
  obtain ⟨c,hc,dc,f,hf,hz,e,t⟩ := add
  let y : Fin k := ⟨j,hj⟩
  have fy : f y = 0 := hz _ free
  refine ⟨fun i => f i + if i = y then c else 0, ?_, ?_, ?_, ?_⟩
  · intro i h
    by_cases he : i = y
    · subst i
      simp [fy,hc,dc]
    · have ne : j ≠ i.val := fun hx => he (Fin.ext hx.symm)
      simp [Nat.testBit_or,ne] at h
      simpa [he] using hf i h
  · intro i h
    simp [Nat.testBit_or,Nat.testBit_two_pow] at h
    have ne : i ≠ y := fun he => h.1 (congrArg Fin.val he.symm)
    simp [ne,hz _ h.2]
  · rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ y),Int.natCast_add,e]
    omega
  · simp only [Nat.mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
      if_pos (mem_univ y),Int.natCast_add,Int.natCast_mul,t]
    change B-j*c+j*c=B
    ring

theorem mono {A C : ℤ → ℤ → Prop} {p q l h a b : ℤ}
    (w : Box A p q l h a b) (u : ∀ R B, A R B → C R B) :
    Box C p q l h a b :=
  fun R B h₁ h₂ h₃ h₄ => u R B (w R B h₁ h₂ h₃ h₄)


def Patch (G : ℕ) (D L U : ℤ) : Prop :=
  ∀ a b z : ℤ, L ≤ a → a ≤ U → L ≤ b → b ≤ U →
    -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
    ∃ w x y t : ℕ, (0 < w ∧ w ∣ G) ∧ (0 < x ∧ x ∣ G) ∧
      (0 < y ∧ y ∣ G) ∧ (0 < t ∧ t ∣ G) ∧
      (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z

def Four (G : ℕ) (p q : ℤ) : ℤ → ℤ → Prop :=
  Add (Add (Add (Add (fun R B => R = 0 ∧ B = 0) p G) (p+1) G) q G) (q+1) G

theorem nearest {D X : ℤ} (hd : 0 < D) :
    ∃ b : ℤ, -D ≤ X-2*D*b ∧ X-2*D*b ≤ D := by
  refine ⟨(X+D)/(2*D), ?_⟩
  have h : 0 < 2*D := by omega
  have r := Int.emod_add_mul_ediv (X+D) (2*D)
  have e := Int.emod_nonneg (X+D) h.ne'
  have f := Int.emod_lt_of_pos (X+D) h
  omega

theorem nearest_le {D X b U : ℤ} (hd : 0 < D)
    (e : -D ≤ X-2*D*b) (r : X ≤ 2*D*U) : b ≤ U := by
  by_contra h
  have : U+1 ≤ b := by omega
  linarith only [hd,e,r,Int.mul_le_mul_of_nonneg_left this hd.le]

theorem nearest_ge {D X b L : ℤ} (hd : 0 < D)
    (e : X-2*D*b ≤ D) (r : 2*D*L ≤ X) : L ≤ b := by
  by_contra h
  have : b+1 ≤ L := by omega
  linarith only [hd,e,r,Int.mul_le_mul_of_nonneg_left this hd.le]

theorem four {G : ℕ} {p q L U : ℤ} (pq : p < q) (patch : Patch G (q-p) L U) :
    Box (Four G p q) (2*p+1) (2*q+1) L U L U := by
  intro R B al au bl bu
  have hd : 0 < q-p := by omega
  obtain ⟨b,b₀,b₁⟩ := nearest (X := 2*B-(2*p+1)*R) hd
  have y₀ : L ≤ b := nearest_ge hd b₁ (by linarith)
  have y₁ : b ≤ U := nearest_le hd b₀ (by linarith)
  have x₀ : L ≤ R-b := nearest_ge (X := (2*q+1)*R-2*B) hd (by linarith) (by linarith)
  have x₁ : R-b ≤ U := nearest_le (X := (2*q+1)*R-2*B) hd (by linarith) (by linarith)
  obtain ⟨w,x,y,t,hw,hx,hy,ht,em,ez⟩ :=
    patch _ _ (B-p*R-(q-p)*b) x₀ x₁ y₀ y₁ (by linarith) (by linarith)
  refine ⟨t,ht.1,ht.2,y,hy.1,hy.2,x,hx.1,hx.2,w,hw.1,hw.2,?_,?_⟩
  · linarith only [em]
  · linarith only [ez, congrArg (p * ·) em]

end SunGrid

open Finset
namespace SunGrid

def startMask (s t : ℕ) := 2^(t+1) ||| (2^t ||| (2^(s+1) ||| (2^s ||| 0)))

theorem initial {k G s t : ℕ} {L H : ℤ} (hs : s+2 ≤ t) (ht : t+1 < k)
    (patch : Patch G ((t:ℤ)-s) L H) :
    Box (Made k G (startMask s t)) (2*s+1) (2*t+1) L H L H := by
  refine mono (four (by omega) patch) ?_
  intro R B f
  obtain ⟨c,hc,dc,d,hd,dd,e,he,de,f,hf,df,x,y⟩ := f
  refine put ht ?_ ⟨c,hc,dc,?_⟩
  · simp [Nat.testBit_or, Nat.testBit_two_pow]; omega
  refine put (j := t) (by omega) ?_ ⟨d,hd,dd,?_⟩
  · simp [Nat.testBit_or, Nat.testBit_two_pow]; omega
  refine put (j := s+1) (by omega) ?_ ⟨e,he,de,?_⟩
  · simp
  refine put (j := s) (by omega) (by simp) ⟨f,hf,df,?_⟩
  change R-c-d-e-f = 0 at x
  simp only [Int.natCast_add, Int.natCast_one]
  rw [x,y]
  exact none

end SunGrid

namespace SunGrid

def radix : ℕ := 1099511627776
def Code (T i : ℕ) : ℕ := T >>> (80*i)
def top (T i : ℕ) : ℕ := Code T i % radix
def gap (T i : ℕ) : ℕ := Code T i / radix % radix

def chain (G d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, v, _ => v == 1 && decide (0 < d)
  | n+1, v, z =>
    let w := z % radix
    decide (0 < v) && (G % v == 0) && decide (v ≤ w+d) &&
      chain G d n w (z / radix)

def Good (G t d : ℕ) := 0 < t ∧ t ∣ G ∧ Net G t d

theorem chain_sound {G d n v z : ℕ} (ok : chain G d n v z = true) : Good G v d := by
  induction n generalizing v z with
  | zero =>
    simp [chain] at ok
    obtain ⟨rfl,h⟩ := ok
    refine ⟨by decide,one_dvd _,?_⟩
    intro X lo hi
    exact ⟨1,by decide,one_dvd _,by omega,by omega⟩
  | succ n ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨a,b⟩,c⟩,r⟩ := ok
    obtain ⟨x,y,w⟩ := ih r
    refine ⟨a,Nat.dvd_of_mod_eq_zero b,?_⟩
    intro X lo hi
    by_cases h : X ≤ (↑(z % radix) : ℤ)
    · exact w X lo h
    by_cases h' : X = (v:ℤ)
    · obtain ⟨_,_,_,_,e⟩ := w _ (by omega) le_rfl
      obtain ⟨i,_,_,p,q⟩ := w _ (by omega) le_rfl
      exact ⟨v,a,Nat.dvd_of_mod_eq_zero b,by omega,by omega⟩
    exact ⟨z%radix,x,y,by omega,by omega⟩

def Nets (G T n : ℕ) : Prop := ∀ i : ℕ, i < n → Good G (top T i) (gap T i)

def chains (G T : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _i+1, [] => false
  | i+1, (n,z)::xs =>
    chain G (gap T i) n (top T i) z && chains G T i xs

theorem chains_sound {G T n : ℕ} {xs : List (ℕ × ℕ)}
    (ok : chains G T n xs = true) : Nets G T n := by
  induction n generalizing xs with
  | zero => exact fun i h => False.elim (by omega)
  | succ n ih =>
    cases xs with
    | nil => simp [chains] at ok
    | cons c xs =>
      obtain ⟨l,z⟩ := c
      simp only [chains,Bool.and_eq_true] at ok
      intro i hi
      by_cases e : i = n
      · subst i
        exact chain_sound ok.1
      exact ih ok.2 i (by omega)

end SunGrid
namespace SunGrid

structure Rect where
  p : ℤ
  q : ℤ
  l : ℤ
  h : ℤ
  a : ℤ
  b : ℤ
  m : ℕ
  neg : Bool
  ok : Bool

def Rect.turn (r : Rect) : Rect := ⟨-r.q,-r.p,r.a,r.b,r.l,r.h,r.m,!r.neg,r.ok⟩

def flip (n : Bool) (B : ℤ) := if n then -B else B

def Realizes (k G m : ℕ) (n : Bool) (R B : ℤ) := Made k G m R (flip n B)

def Fits (k G : ℕ) (r : Rect) : Prop := r.ok = true →
  Box (Realizes k G r.m r.neg) r.p r.q r.l r.h r.a r.b

theorem turned {k G : ℕ} {r : Rect} (fit : Fits k G r) : Fits k G r.turn := by
  intro ok
  refine mono (reverse (fit ok)) ?_
  intro R B h
  change Made k G r.m R (flip (!r.neg) B)
  change Made _ _ _ _ (flip r.neg (-B)) at h
  have : flip (!r.neg) B = flip r.neg (-B) := by cases r.neg <;> simp [flip]
  rwa [this]



def Seeds (G : ℕ) : Prop := ∀ D : ℤ, 2 ≤ D → D ≤ 14 → Patch G D 12 310

def seed (k s t : ℕ) : Rect :=
  ⟨2*s+1,2*t+1,12,310,12,310,startMask s t,false,
    decide (s+2 ≤ t) && decide (t+1 < k) && decide (t ≤ s+14)⟩

theorem seed_fit {k G s t : ℕ} (p : Seeds G) : Fits k G (seed k s t) := by
  intro ok
  simp only [seed,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b⟩,u⟩ := ok
  exact initial (s:=s) (t:=t) (L:=12) (H:=310) a b (p _ (by omega) (by omega))

def bump (k N : ℕ) (r : Rect) (i z : ℕ) (t d u v w : ℤ) : Rect :=
  let j := flip r.neg i
  let D := r.q-r.p
  let W := r.q-2*j
  let e := 2*j-r.p
  ⟨2*j,r.q,1+u,t+u+d,v,w,2^i ||| r.m,r.neg,
   r.ok && decide (i < k) && !(r.m.testBit i) && decide (z < N) &&
   decide (r.p < r.q) && decide (2*j < r.q) &&
   decide (D*r.l ≤ W*u) && decide (W*(u+d) ≤ D*r.h) &&
   decide (D*(r.a-v) ≤ e*u) && decide (D*(r.a-v) ≤ e*(u+d)) &&
   decide (e*u ≤ D*(r.b-w)) && decide (e*(u+d) ≤ D*(r.b-w))⟩

theorem put_flip {k G m i : ℕ} {n : Bool} {R B : ℤ} (hi : i < k)
    (free : m.testBit i = false)
    (h : Add (Realizes k G m n) (flip n i) G R B) :
    Realizes k G (2^i ||| m) n R B := by
  obtain ⟨c,hc,dc,h⟩ := h
  refine put hi free ⟨c,hc,dc,?_⟩
  change Made _ _ _ _ (flip n (B-flip n i*c)) at h
  have : flip n (B-flip n i*c) = flip n B-i*c := by cases n <;> simp [flip]; ring
  rwa [this] at h

theorem bump_fit {k G T N i z : ℕ} {r : Rect} {u v w : ℤ}
    (nets : Nets G T N) (old : Fits k G r) :
    Fits k G (bump k N r i z (top T z) (gap T z) u v w) := by
  intro ok
  simp only [bump,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h,e⟩,f⟩,zz⟩,pq⟩,jq⟩,l⟩,a⟩,b⟩,c⟩,d⟩,x⟩ := ok
  obtain ⟨t,dt,nt⟩ := nets z zz
  have hs := extend (old h) nt (by omega) ⟨_,t,dt,rfl⟩ pq jq l a b c d x
  exact mono hs (fun _ _ => put_flip e f)

def grow (k N T : ℕ) (r : Rect) (i z : ℕ) : Rect :=
  let j := flip r.neg i
  let D := r.q-r.p
  let W := r.q-2*j
  let e := 2*j-r.p
  let d : ℤ := gap T z
  let u := -((-r.l*D)/W)
  let v := r.a - (min (e*u) (e*(u+d)))/D
  let w := r.b + (min (-e*u) (-e*(u+d)))/D
  (bump k N r i z (top T z) d u v w).turn


def root (k c : ℕ) : Rect := seed k (c%32) (c/32%32)

def orient (r : Rect) (c : ℕ) := if c.testBit 12 then r.turn else r

theorem orient_fit {k G : ℕ} {r : Rect} (h : Fits k G r) (c : ℕ) :
    Fits k G (orient r c) := by
  unfold orient
  split
  · exact turned h
  · exact h

def walk (k N T : ℕ) : ℕ → ℕ → Rect
  | 0,c => root k c
  | n+1,c => grow k N T (orient (walk k N T n (c/8192)) c) (c%32) (c/32%128)

theorem walk_fit {k G T N : ℕ} (nets : Nets G T N) (p : Seeds G) (n c : ℕ) :
    Fits k G (walk k N T n c) := by
  induction n generalizing c with
  | zero =>
    exact seed_fit p
  | succ n ih =>
    exact turned (bump_fit nets (orient_fit (ih (c/8192)) c))
def normal (r : Rect) : Rect := if r.neg then r.turn else r

theorem normal_box {k G : ℕ} {r : Rect} (fit : Fits k G r) (ok : (normal r).ok = true) :
    Box (Made k G (normal r).m) (normal r).p (normal r).q (normal r).l
      (normal r).h (normal r).a (normal r).b := by
  have f : Fits k G (normal r) := by unfold normal; split; exact turned fit; exact fit
  have n : (normal r).neg = false := by unfold normal; split <;> simp_all [Rect.turn]
  have a := f ok
  rw [n] at a
  exact a

end SunGrid

namespace SunGrid

structure Plan where
  k : ℕ
  T : ℕ
  N : ℕ
  n : ℕ
  left : ℤ
  right : ℤ

def Plan.goal (s : Plan) (G m : ℕ) (L U : ℤ) : Prop :=
  ∀ R B : ℤ, L ≤ R → R ≤ U → s.left*R ≤ 2000*B → 2000*B ≤ s.right*R → Made s.k G m R B

def covers (r : Rect) (s : Plan) (m : ℕ) (L U : ℤ) : Bool :=
  let q := 1000*r.q
  let p := 1000*r.p
  let D := q-p
  r.ok && (r.m == m) && decide (p ≤ s.left) && decide (s.right ≤ q) &&
  decide (D*r.l ≤ (q-s.right)*L) && decide ((q-s.left)*U ≤ D*r.h) &&
  decide (D*r.a ≤ (s.left-p)*L) && decide ((s.right-p)*U ≤ D*r.b)

theorem box_sound {r : Rect} {s : Plan} {G m : ℕ} {L U : ℤ}
    (fit : Fits s.k G r) (valid : covers (normal r) s m L U = true)
    (lr : s.left ≤ s.right) : s.goal G m L U := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨o,e⟩,pl⟩,sq⟩,al⟩,au⟩,bl⟩,bu⟩ := valid
  subst m
  intro R B x y h j
  refine normal_box fit o R B ?_ ?_ ?_ ?_
  · have z := Int.mul_le_mul_of_nonneg_left x
      (show 0 ≤ 1000*(normal r).q-s.right by omega)
    linarith only [z,al,j]
  · have z := Int.mul_le_mul_of_nonneg_left y
      (show 0 ≤ 1000*(normal r).q-s.left by omega)
    linarith only [z,au,h]
  · have z := Int.mul_le_mul_of_nonneg_left x
      (show 0 ≤ s.left-1000*(normal r).p by omega)
    linarith only [z,bl,h]
  · have z := Int.mul_le_mul_of_nonneg_left y
      (show 0 ≤ s.right-1000*(normal r).p by omega)
    linarith only [z,bu,j]

def schedules (s : Plan) (m : ℕ) (U : ℤ) : ℕ → ℤ → ℕ → Bool
 | 0,L,z => covers (normal (walk s.k s.N s.T s.n z)) s m L U
 | n+1,L,z =>
   let H : ℤ := z % 4294967296
   let c := (z >>> 32) % (2^120)
   covers (normal (walk s.k s.N s.T s.n c)) s m L H &&
     schedules s m U n (H+1) (z >>> 152)

theorem schedules_sound {s : Plan} {G m n z : ℕ} {L U : ℤ}
    (nets : Nets G s.T s.N) (p : Seeds G) (lr : s.left ≤ s.right)
    (ok : schedules s m U n L z = true) : s.goal G m L U := by
  induction n generalizing L z with
  | zero => exact box_sound (walk_fit nets p s.n z) ok lr
  | succ n ih =>
    simp only [schedules,Bool.and_eq_true] at ok
    have h₁ := box_sound (walk_fit nets p _ _) ok.1 lr
    have h₂ := ih ok.2
    intro R B a b c d
    by_cases e : R ≤ (↑(z % 4294967296) : ℤ)
    · exact h₁ R B a e c d
    exact h₂ R B (by omega) b c d

def AllMasks (Q : ℕ → Prop) (n c m : ℕ) : Prop :=
  ∀ u : ℕ, Idx n c u → Q (m ||| u)

theorem split_masks {Q : ℕ → Prop} {n c m : ℕ} (h : AllMasks Q n (c+1) m)
    (t : AllMasks Q n c (m ||| 2^n)) : AllMasks Q (n+1) (c+1) m := by
  intro u i
  cases i with
  | skip a => exact h _ a
  | take a => rw [← Nat.or_assoc]; exact t _ a

theorem count_le {n c m : ℕ} (h : Idx n c m) : c ≤ n := by
  induction h <;> omega

theorem no_masks {Q : ℕ → Prop} {n c m : ℕ} (h : n < c) : AllMasks Q n c m :=
  fun _ i => False.elim ((count_le i).not_gt h)

def scan (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,c,m,z => c != 0 || f m z
  | n+1,0,m,z => scan f n 0 m z
  | n+1,c+1,m,z =>
    if n < c+1 then scan f n c (m ||| 2^n) z
    else scan f n (c+1) m ((z >>> 16) % (2^(z%65536))) &&
      scan f n c (m ||| 2^n) (z >>> (16 + z%65536))

theorem scan_sound {Q : ℕ → Prop} {f : ℕ → ℕ → Bool}
    (valid : ∀ m z, f m z = true → Q m) {n c m z : ℕ}
    (ok : scan f n c m z = true) : AllMasks Q n c m := by
  induction n generalizing c m z with
  | zero =>
    intro u i
    cases i with
    | nil => simp [scan] at ok; simpa using valid m z ok
  | succ n ih =>
    cases c with
    | zero =>
      intro u i
      cases i with
      | skip a => exact ih (c := 0) (z := z) (m:=m) ok _ a
    | succ c =>
      simp only [scan] at ok
      split at ok
      · exact split_masks (no_masks (by omega)) (ih ok)
      · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
        exact split_masks (ih a) (ih b)

end SunGrid
namespace SunGrid
def Reversed (k m v : ℕ) : Prop :=
  ∀ i, i < k → v.testBit i = m.testBit (k-1-i)

theorem reverse_sums {k : ℕ} (f : Fin k → ℕ) :
    (∑ i : Fin k, f i.rev) = ∑ i : Fin k, f i ∧
    (∑ i : Fin k, i.val * f i.rev) + (∑ i : Fin k, i.val * f i) = (k-1) * ∑ i : Fin k, f i := by
  refine ⟨Equiv.sum_comp Fin.revPerm f,?_⟩
  have e := Equiv.sum_comp Fin.revPerm (fun i : Fin k => i.rev.val * f i)
  change (∑ i : Fin k, i.rev.rev.val * f i.rev) = ∑ i : Fin k, i.rev.val * f i at e
  simp only [Fin.rev_rev] at e
  rw [e,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Nat.add_mul,show i.rev.val+i.val=k-1 by rw [Fin.val_rev];omega]

theorem reverse_made {k G m v : ℕ} {R B : ℤ} (h : Reversed k m v)
    (a : Made k G v R ((↑(k-1:ℕ):ℤ)*R-B)) : Made k G m R B := by
  obtain ⟨f,hf,hz,ef,ez⟩ := a
  have rev (i : Fin k) : v.testBit i.rev.val = m.testBit i.val := by
    rw [h _ i.rev.isLt,show k-1-i.rev.val=i.val by rw [Fin.val_rev]; omega]
  have e := reverse_sums f
  refine ⟨fun i => f i.rev,fun i hi => hf _ ((rev i).trans hi),
    fun i hi => hz _ ((rev i).trans hi),by rw [e.1,ef],?_⟩
  have u := congrArg (fun n : ℕ => (n:ℤ)) e.2
  simp only [Int.natCast_add,Int.natCast_mul] at u
  rw [ef,ez] at u
  change ((∑ i : Fin k, i.val * f i.rev : ℕ):ℤ) = B
  omega

theorem project {k G m R B : ℕ} {A : Finset (Fin k)}
    (h : ∀ i : Fin k, m.testBit i.val = true ↔ i ∈ A)
    (proof : Made k G m R B) :
    ∃ c : Fin k → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ G) ∧
      (∑ i ∈ A, c i) = R ∧ (∑ i ∈ A, i.val * c i) = B := by
  obtain ⟨f,hf,hz,x,y⟩ := proof
  have zero (i : Fin k) (hi : i ∉ A) : f i = 0 := by
    apply hz i
    cases e : m.testBit i.val
    · rfl
    exact False.elim (hi ((h i).mp e))
  refine ⟨f,fun i hi => hf i ((h i).mpr hi),?_,?_⟩
  · rw [sum_subset (subset_univ A) (fun i _ hi => zero i hi)]
    omega
  · rw [sum_subset (subset_univ A) (fun i _ hi => by rw [zero i hi,mul_zero])]
    omega

end SunGrid



-- Lift the selected ten-site witnesses to every eleven-site support.
open Finset SunGrid

namespace SunDrop

def Small (m : ℕ) : Prop :=
  ∀ R B : ℤ, 50284999 ≤ R → R ≤ 50320000 → 1497*R ≤ 200*B → 200*B ≤ 1703*R →
    Made 17 24908083200 m R B

def Valid (T : ℕ) : Prop := ∀ m : ℕ, T.testBit m = true → Small m

theorem joinBits {T U : ℕ} (h : Valid T) (k : Valid U) : Valid (T ||| U) := by
  intro m hm
  rw [Nat.testBit_or, Bool.or_eq_true] at hm
  exact hm.elim (h m) (k m)

def mirrorOK (r m : ℕ) : Bool :=
  (List.range 17).all fun i => m.testBit i == r.testBit (16-i)

theorem reversed {r m : ℕ} (e : mirrorOK r m = true) (hm : Small m) : Small r := by
  have rev : Reversed 17 r m := by
    intro i hi
    exact beq_iff_eq.mp (List.all_eq_true.mp e i (List.mem_range.mpr hi))
  intro R B l u x y
  apply reverse_made rev
  change Made 17 24908083200 m R (16*R-B)
  exact hm _ _ l u (by omega) (by omega)

def fields : List (ℕ × ℕ × ℕ) → ℕ
 | [] => 0
 | (m,r,_)::xs => 2^m ||| 2^r ||| fields xs

def rows (test : ℕ → ℕ → Bool) : List (ℕ × ℕ × ℕ) → Bool
 | [] => true
 | (m,r,z)::xs => (mirrorOK r m && test m z) && rows test xs

theorem fields_sound {test : ℕ → ℕ → Bool}
    (sound : ∀ m z, test m z = true → Small m)
    (xs : List (ℕ × ℕ × ℕ)) (ok : rows test xs = true) : Valid (fields xs) := by
  induction xs with
  | nil =>
    intro m h
    simp [fields] at h
  | cons x xs ih =>
    obtain ⟨m,r,z⟩ := x
    simp only [rows,Bool.and_eq_true] at ok
    refine joinBits ?_ (ih ok.2)
    have h := sound m z ok.1.2
    intro a ha
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at ha
    rcases ha with e | e
    · subst a
      exact h
    · subst a
      exact reversed ok.1.1 h

def hit (T u z : ℕ) : Bool :=
  let j := z%32
  let m := z >>> 5
  (decide (j<17) && !m.testBit j) && ((2^j ||| m) == u && T.testBit m)

def Hit (u : ℕ) : Prop := ∃ j m : ℕ, j < 17 ∧ m.testBit j = false ∧ 2^j ||| m = u ∧ Small m

theorem hit_sound {T : ℕ} (h : Valid T) (u z : ℕ) (ok : hit T u z = true) : Hit u := by
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_iff_eq] at ok
  exact ⟨z%32, z >>> 5, ok.1.1, ok.1.2, ok.2.1, h _ ok.2.2⟩

theorem chunk {T n c m z : ℕ} (h : Valid T)
    (ok : scan (hit T) n c m z = true) : AllMasks Hit n c m :=
  scan_sound (f := hit T) (hit_sound h) ok

theorem finish (h : AllMasks Hit 17 11 0) :
    ∀ A : Finset (Fin 17), A.card = 11 → ∃ s ∈ A, ∀ R B : ℕ,
      50284999 ≤ R → R ≤ 50320000 → 1497*R ≤ 200*B → 200*B ≤ 1703*R →
      ∃ c : Fin 17 → ℕ, (∀ i ∈ A.erase s, 0 < c i ∧ c i ∣ 24908083200) ∧
        (∑ i ∈ A.erase s, c i) = R ∧ (∑ i ∈ A.erase s, i.val * c i) = B := by
  intro A ha
  obtain ⟨u, hu, huA⟩ := mask A
  rw [ha] at hu
  have hh := h _ hu
  rw [Nat.zero_or] at hh
  obtain ⟨j,m,hj,hfree,heq,done⟩ := hh
  subst u
  let s : Fin 17 := ⟨j,hj⟩
  have hs : s ∈ A := (huA s).mp (by simp [s,Nat.testBit_or])
  have exactMask (i : Fin 17) : m.testBit i.val = true ↔ i ∈ A.erase s := by
    by_cases e : i = s
    · subst i
      simp [s,hfree]
    have ne : j ≠ i.val := fun h => e (Fin.ext h.symm)
    rw [mem_erase, ← huA i]
    simp [e,Nat.testBit_or,ne]
  refine ⟨s,hs,?_⟩
  intro R B a b c d
  apply project exactMask
  exact done _ _ (by omega) (by omega) (by omega) (by omega)

end SunDrop

namespace SunDrop
open SunGrid
def table : ℕ := 29731025061635109460167140486472703659922024390421179765751524356877740089321378912997201110480741476752991274658236120261994518388827393548360200707468172336942178688588129124570639740212467522036787656420552666906350508166811234962641161220092656698029180229724719162701137303354999903234431581088722116395572715146936843364611368652340581530202910787956746687161671712233816629935706120984656732086230816224087615346045161035414903517679730183392552273596703676266593519104531093183369322133055967528103807570050504821098291104551331975196644199717611715142722413149749402300855127890002808912378815951359251558278175924373640660139417784684303151484512411057411955145406280215818732425167039070915679036632385820015691486465622863491718474418966153631381836102204365224674954886324650239894352244007529616940061059744066077157610093210740719684526866340191324891656549734056953410054641807013562910148316608043276358814997616899921885789976468636024011949432540606451965607888851984824454063901851750834048020443401173404629290118324552781518467355599056569869990560156415441216552406057107534018243276801730888865828313368789983649838876729618612076176196054396509062970299516137061722096286083327678415645598326375500108704203658831660163221298614589715672281190101596945324715777066183537883238258990329006185127588632974553397431526835419436175639553432877873503589649820883803919117256989620113345149535407471293142239059343859647177190916176676005738473103499379133859883959101193169609460301259474616111954631622541995426691490869133539649443834829429135537971781411703642246846088557714922689501734955065900889940560985065919322998314993051368164381055584113354093673649384732778486846427756637397580195003549723712462561019280851974573719490809073696399889064480510780206882649599280132112300663504089087385626426080241202229899631103503478622586091189224904997085582886739190692338188591546240169520100442519638001014330899514265144
def samples : List (ℕ × ℕ) := [
(33,20815935236353740966440379642862597235716613865626989896403674518349346670677902760590150408722776573170483540785452737517451182822446869857433641126523763863198020401355716778903208403277625697477104204197895186450003890023275908466202762255884595253084733650510403267404186809572964739962943956456031774543753546714601293070518244091916198569215843720038854806668842639886485302253568),
(32,18931968013728367622784127285005462965608688335992364977419426022051440763326698132215251420719528508213431521204142494406912407718073123798996382524401185587778861642825527597850851209551275918699364417379116647479864961928708493275190008589893922305396489495005952485323662495584708275858601977883024851592811993849611856230179451221628574360405376973476391766920003844096),
(33,20815874312683133657302242153959625222090170552180202515628268900097695220561214233064750264732719556395183301738538377386868564766765990336473362031185682303547406998919808464086942012437805542475628012207478461573085916607273327536463184285124729263495385320838604312160980359080433595297656366658213814408014044250029453160753103888798823488532357320299574284308589187587681007139840),
(31,17218543951006818659358566475393102457193027863415671943394677557641213670168813359350913625862300262574119120613303583004753022147190362721112427794590318919014641958735865824864637279505012740949888499045798679940097378095182878810795125353996724700828613536825269470961024576318748498450729179918226121908902303734410367990515578841535247978347188030566895616),
(39,36778537063302154931374175543549225157682343567180719359471986894600581687817988937497772568743891308591741605143747574127005834572487532264305211194010497749086627729001260598012371219724302971488991805557529888988386999661351949118878090114105014989926023327407615422241883438011065411595196716564609093815272114452701925529228780010915859648297101776624525435187005154454949492431742108426636172013935598150341084265443200246767629122166819235961475553280),
(39,36778548084076113936213033019352061848672827793007029067900735673875055064399131192813374147518167339430979205974341765537866496595994122158876957906217927335338378988854811358561802655687034111684976121945207947635385156932857724134628427864735135313770577598150375731468134002442722175680933320925150465980250974081252785786056040772655405001222205778546032225108384761293472990253270683165818889378636726701499306593310242581049198387539752996367271502640),
(33,20815868227813112562417723443475551601153780332330210514952438393683696437024167086563213019701063010257227946678163489896911490671639458115318271828157826606560749489886145491783407300689200246477074330272843361327175611008792026084615023016946776349808959416283227590626524946885651921170909497427265998871917187728425116574713995389880848097971770994950143613978344617274507853282816),
(49,94971238051999157767822762480243650019957492130339137708530762022846114359693916070948048327101115103198707047964877186876601949781519359167148817446476701651148292792374850472875771274579094951610883540689620972401531384293099832961684802120379644319322815976613872506388769348376617879284269600280779547438915714321315940297344227975023456358223193741272602378453567051432188627158249741468930519418752863717774677258291233640251813271782847876276306531144524363547885706259537634192692406118173138785289439415458453755241980685254324034053245370581732089459894043635470774272),
(56,184497535070081483445041761218463439390284474387037944731912471637480809033833879702200948093036466104829176753037879919989490258618508545430579688761093332266053540826676109185902788267822943003599795439488774340824936933996333469078636818581814863145229679857203471934752113723197134847789512759544436272697894521540027680739165290560489245729405548459138427761542035682913244079908412743270078822642133745295924115715534247053288861807364079951947249291211576682302555587353308239096907802308770866850384815742619259191722363414209729419891592690138061464355328617784608456217294262431896885677190746308716605730055890554580462335317850952526737165133835463680),
(49,94971153265559656311195222762081395819144225825149963252022713019359310799985140902062277018011625658898936446670024476062156411949448285617627110459138529465380502536168574670028717390965944363063459440497807878253602229530633645713146380247340336511391566886530352838517565390284168266128751361601142043768478985857876037206340659121792586715903337354021120547222158808447729996084329059653018547375484761066803801244649731396133380999329102537634432203907388096326527743320438590315357279521097219705064747849408461722159760496074312787373578230860103437909696164862238787584),
(64,394084436280554899431855012253825400526026595023731237591470280318256333912369048378960428455881491525736158454532402659946834843414652357019696563666434103131425487527040596624539302774279944802409494731340147941972592191007139393151942450470987092989562476389199841978681411336716192116775514502332150089574707326235291707277286911421744980518110010437535305572495060285071106568015896111346530790176379371125601236882600591371080274346996861143030303530830264639671574114255361840359429685167296547547960124917497323337621304169897809347763744330734623677730140065767010885742300031989930211157873531647996668685417620970978323659588413509496221575441598140689560031489119226719262204297800433189709495558362028303685121315910354548383898921099183707232256),
(65,433300391868947116256350174942576736999256268865055190179893482200173057316956195878139134816135926138191214452995597054193334430686689338104180905445866121015750805948156113414033522801902196391883503357959784369143127844008416778860690937368531486548524872706537838014008712756152462464551647636198416462003368928626517901379969731764763049126798166110989256361375649004005973599880381876927562127374844479019725185502291444892440309546133865439581960134189111792204829524210995178436871460164400942441389021003164228358073099313390708598987071442538596289071750983944745256771626497576825242737076325852822587909552356413079719940395092894378002564259878019511490650935375012994418677285396608773265655122735788294457425860839442140104286901363040228770498444705391744),
(68,575954976590800076871039037890595790623135293857148916172394555565955220414661219373353690175906053484087313587160173882049014087993199264427999291835776532742274586929087868029836253153743358678949487972277180302165729544470652461935303692933513859868906865517121908777768508637180612068859610399937931326903685509877305303327615951196032767997686684386151599243008124642432196120224801670189901139290321357029308124332651748149368870548813305469473682527340275912788650363740365237596048259995675498676680429160029296848918248219413026590330468147680721007537944012480876028809229376813240607524955531647713163106988667646077579119134674472497344258115158048640540532784261092651391796624920496212466786807892095965784525831973932327735603747218403146180768710178942342221301705049127919325987891853396992),
(78,1487259476657504789073733531904104671655102193998886013650581856949956935745345209081970368670678675861223670839452908644712709216100158014743407085119183921721852257377526894261543455390389029212254042399947865209229655751553103514193050746681277072859419145751577028599713085998639313297896231777232439873201966002018123597777936744300487895034270358995576829770253689581147461573816233726611668769653263827486522715918054457306108206794825388096195127591467858924566283660059998488853093155186336286911629033827747412394299494956925463656084149049714246554234026434728786085082482726295837761962447501158641834138711644540760248946689123585310459488776240058368817529291812265487251960076118409569070293182647242204113248487471941798929332799646247095531494220883486938247866895095537173782959025349449280550191401612493502069654812591038329758481083392158198428696217444618440560830091630010910940233468866091537271568148480),
(64,394084361133301186017046421480360302835963733295190242059753806060145697275949719301738534042617620773627492688149086802682697466104071475540896549874867296902391163579333083361825353481405665768752697393959499865781764855119863602575840401368210238692563464132321688825509985446025524475204166625108016994802549787469204564336283761293837760414384876111787141318264734175758430830552908153640441695152792729367159354280869870430396037150795695093095837713579291354398944262708528598913342505389048490809242223021331169511649919625574434465884399194169418671327558281057661476060456451817967142466143150941187141725943332281917963553432806182572896943230136326929414858500553519778344180767394827847668627354459135538661977305063278642068858921939539552792576),
(66,476418716851627059954829694001429992365791982722934302299619471019535191365727665105056658409199229380659629805122512086721731417806516201923068234451508611113898113322674916412754744664268811000553537789163336688652701373724506202806074914648133499400597106021642017730776796327006862640970271690621803379027566243824908837115170721211817694751029131264069414265305492789338750612242803643731265305117626218952429195269347016366296609624902747637052672206816684949927537886341679627663644927390525506352153668019707397631411154938373014714466008734548637415158191888603402820353493104098137275321242280797897165252643674207376145773981143125930470955076919397550558176365130629574921855068243422085530838581617949849671458863712307887199491628970208672013782337022307646050552995328),
(77,1352654326897820180745492370320206781079119307450940463100958476348547250769050448316035563622601477930447937696676390021149248464167946718684521934860839575844847385650782639130792615866008502692085058141694584291941601134530527682152348283201946829153873060499437121626458697152929806302912881663923050620359700272874857141959075490686779885305514514135826107181156598449288937351062775902564977620547427472268537806159368265330425743941731138308068365985749056957302050398626281644906808778421529704482548402665737693876795000188901778282536017522116255069723493173263392313994235434201834501703015734585285066935464445911988407131023993036133223532001017020333596620496916778455153857777637437344812010928142425617432169864047212549445490332665677344233712471628365620432008152943955353538185711548115722843232513266881117628356175450499814097458248305232568080148429098044872434745860447906357243985486836887688),
(91,5104867356740476870974734250476971947694314417585295114552570915002178669900490630204483842194662421506441053680072850827981676777002224017747421010517787669294055948690184984415055683267320347946117374663561569791124115103142480327383479756496057604462146559425760828571335020116740280983786057124153479237264406361318205990961701010043826834380558529943446434907448820814099840666931885248818102908785373415979877064355141821065218454993941480087693162531781370645565295382634146976307269474984812186602588747216090981708485783765109004679556670425205898350539301417578646494066318101852312108405335585908153402216064673425779788104420752229554557256537901794552823750874440692714553538916901917476545944231749859427801379112515739773270669406164022366993534542920409524337822988447774839255705355186777621617984157586459989908229434665592827537123457269030711403363095729887510463310498126104139377044600567700296874908262567840601765933253621387413219509674822803952823690959316045180429402650358314639069376360831376610179413626548844319978635588292481648400528954451420071250944),
(82,2173631968115535281005651288736624242894064859758004447935668091849765167566818918921158006451133135442112086621776335380046695481557765555902336875012905405160099010675631263841126750483670137809546345203597273999410122760369923962771217783655479121439008204920117047571617821556467903706238903408641727325142276851108801480046180228738718943314502987412780178589577782255645099846453531165535334897895196289718883353366044092994268322510978821245842874717289982009291691529092476418249248585395004777060569751943053690306610886944397693924004998813948708193429365797965340226473443791982553236881668713373495588082488098003827912125390803260868667249863927229610435617519887939730092906966495647542979757009107466025533019120902773009951688450649467709014766311118270200747645322269887112001030085841083435825237515765137062985103475054555501978506211593104083240020131625023815744421553377238976492526282150606136051869006528447690595649750498938168354761796716215829787264),
(76,1230232142716598693176579030978298015056892724414154774923514252409635082432523158941419096857225473831430520441066144852397959671581779061354657737712466533194267811208569909213309826701358267203661864069003598191338100621812119747110427267679548493750189841984930053367143797769716153661502935046055977524083269664052008417076918069775440391967643518299342360885856771738098849995755438179023316579439841722008714676815188271633841136859051922271594540029708003526811325751438963989976616039898090228253144574275611316362281075918579714196995259413202087683596184016814396522839166482698715479369752622200927052727892713312366447376926529549181950304152126455964611856510519206773663853754257006278024296557578493990508345249163349690580741053346313275956292703710143223141024609277509065776467153650567564721007014725424989294359593819645175742156668510332457700038184610933920425982678314753621944320),
(82,2173631706214964945074525034882689860951030750767101042560112437476548303716573723030499922083089096078509139694854071523324923327884120528132511827787139356206214935236605466949174963566617156494763171785960417008586138137156802953920045640444066397497935629367875871547572168423274486153451722085583969158183239713915644819197600934908029964154662198074535910946667713917367871287854849349845065440802464438375055259294576806314248914812562610278149565636903494825571374613871668969181462404384661914377276682367824980749468416137137568157759094725680280240638036375022108517226481537522642202725587733974494415264492606724367099562101907659425533795902714227536474741609925376821959469957614583814256385747612912709895313798477726125366774845548996622719565349317139804204324875337056904654901500359894362953418099089829747055756564242601013125123473762813675039386504300903456731374864924680773258620586393895777560488189286768369170697691153575597039021904808573514781696),
(81,1976906609473193646436987790804672207043340947370943483255905042589167812865789932495986082259485698452454072947749794324140925283185577050458949031508002738283919415435065525389867134158960035017263009853820282183969918512715757810857108370697502929689616032344454380393635678845921230077471518103239542706265214661421267931811984866694490328679424245172518166795442199070415333338243058253572739970759183377655609661653651038570080292646792454783632105718826028226004084496882731590471793613616695375202213989466024708346757628834287799119568343037668119041568451028064515431331526617434535168149884051740819532833376275437440320049946126354409635055291754847318174722406873967771422178795115184817671389880051543557486252359538264935583139548353246846082138199256026922323527891701867639111339460171298129418678607809206687418839426790878736412829799194922139758108642074527822935311015137322040326268549117425863261498364736192663308440658874397074539931393152),
(81,1976906739963823298952717935096163476617912631543112974873487675633638627970645022474599411951432797116958020320504786946218427316629126599505047338752841003123872935272042740163752005422421378501399361850505882408373957012584975289400139036546979039319215467995510196517850451612244584380498431284462587453930225917801578906343102468816419182384890609971305743228699860666317539176566236362723535383907188264727118849794565875346437580928495232872083821628331039274912062537375068626166425036077898277702114019823429737218761788594369652638871517389853947965913378958915353406626543239385916240681666070115964397645299607676195512246977706650630756923669133834851021183887425493904042903705814823891447700682732592889386108943603488203600664487926147955644150095647801560361471221848888590939708500780468202776277633503179808734862822972686889941584739804645235636029777153315150504702654343575267677035360531740189660051457575448767657489907121418462084329546112),
(82,2173631698244078021768151936328580464238745067706922368187394508582400271886454056906918986432558879676425933494330287611744737043644796664352647317172264236847101811669477599729197291404667496347751047196604153201187982418399575590834587332366247096039466677856272163290369270314509533517810671968577624903274022095082913124976106651037443413634479098046633160355062785548746090590920120696329850052201893250983089839631831485819072474248289394263107404066242022726273644715698406712352269214656018810209088776812123305813448961006772971633976925065453761476458201091813701058273942966555757674639470013744166427839598239708257134194851019959264894367451158464238200646451450726826672461763360933201313513193898998562980121678634677181493724847265406817505902237412879439679251051837005431198595582517064475321497598751945293057330347429420840508551722484403218239524127939898799419896258704095127733124646974466146712836231470063336335905261896086295508797295686841522860032),
(84,2627759456786893653574249622430900325477409421590410082842598819540741570888796211224192217250897406820851417016743247466219303865429765724678147369446081393372861618513462100583545965928955574955325734018053048904740127839321930145934705021767940569316766909628369302283182329090473904986109659726203326839802287231478833684472116391724143991090459334645774600421135523582996561363272935249792921297729736335878587691112094964787858985378204946934132303877140889859377844613000907809811737546997049615296297194839136771005169016371812902732055044887200466868163266491428524533455155733987005813724721086961008028917651903990167200544638490067876753557052965957616427132463867767298874752478764639190476373758558997526064957394941697269362905599579151917185884478420805853713086039635503891924574522214609515051779734568848586016278131424881600584186774804349145725704712500083468709597619291010493385244217790221587779780074340641419219416951083090799584135795098323466706334737726996104994468878848),
(95,7460770886320436757282316120015125173907089066345599803991658985287575101949401250209279855832107054318422244915982150712557769612088115961191881546268311144472696746553145781681225092372126888725309944650647219375832694503160497917410005607969266122379697174040887338521868825382683295060920670794871331849900920463654281217955066781087540558351547314053381722366890745070572200987442488473781267707339570114256824290295035333785255549183692693841073967120097583117092447217279980552475229125907579986349308449826431547633441850600137859894242397209219587275760909894574031441399761811119747281465968982752570975005060560893693090566655062366022637603845641519651832998675541129995049678532892851281674758414186237855527533068224082288015023778832877049342300841851118386132573358829729767430094044194267046609638289785168713479869103570445173404401598075408329165889566802138715359517783531022560901167160440977453996278217091087917179612614028831703391883922143372047424540842188188711610581938634169214810019640304121055948617159607429035329276217362890685385197037921009069041931126144402110542618803064174582107180486528558592),
(83,2389933398086532149657856306934975516913230810746816903096365329717974631827654216475039390091160859414385310792904890261349399726361181185450036509365704335531642128305828804373549174936034685091469231806093615633572729824311202888744655569900213682867908271397591764651139643756693062320837715408823312154047141614418669477671487870293422809977262681336394954744391960220885869409647743429166268450635954040576786006129176193541600424471119501879559812002560637794648310567916888757521923448434221502314317916430183127864403074037195741929923298721420547324224922142328834802222140621338480195578528145312705372927390140938426083498577182525518609992729395735781311819783734791988230029422451481726455484703825013352178320797681582147060922378205463849766383521397632972368441786229456216861943302101043854250680698958264811018865222087009061338445815845422555142655297162723116658116315394022679698281359919543208940428730923919399450354500749737732905033851025157636030764173928360960),
(92,5612860276008703918884325146523411259263678858405400599545274412846168998285419577868049522631199674531208932016978494145832031750345234296953899887286327398389335171948767523675699768127381003622136395384347578057965657913137043157768766308366476454096523016135666218052669440391515725393643612421902100297693224603649412878363591114913483970572225142440915448225266801358970417313200866907545739977425758033732441113178429288534442637066416785855580393840660952106553750129984513687581441991608099316717933069956545158897845276542938521357271380650839657903151411535649953711900223753008736477887305068654250565420036732026180203218753185793418761758598042374236196163142791499127865957931527623707715222362145987630465603238707832820050167439964516673966466384917107029664605425698811499053173507525609658982242726763138214236669228331346960725733135201872891582965183085029629151348560281508215277541682456011720216910596573630936883137768051988581795734210147263648520614841856901883658048617687984711209060091207781038391110602274412895596774837761805935776059783778362924455195689554016896),
(83,2389933435646887245975761551003861054544703071148214632793051081935097841038056291442328277964432586889684383661249827095524755164657300060334901363231646544505413799673538526987156240374900371747781152872543841696728370230928785528680596613646352679046776193052084359169422529251930667373037078055127164078442864120097597222720677081755069643490076831141642719289512319036958728640006769938767277291868201545605458219560484976653778408822031186503389162131790384426280793426610909050155494860619905544258108979803783331731994953496085318565033482006187784159515738072742572404376862331659758694459239830809790949849563502234653787916270162166179535089207566772499366990816902264899085571566733385035438861963460067407347833877676729260423642432735369661151986083569477769797693936901913458770144029445695754629104105039950487742246508280622622819988261216533079815757230407878621125938171789523312130277517225911880368489027994056047091642706638169339249998767962787529449712788924092608),
(82,2173631788201230441339997547594396769225443222691724600147707694309363918367358135250988487889394711243827684850672428824370117532378567349320757937718838427551662667614418301438968812008647778464977437386305087773832831925973978510798346051441344279204101550104942115264199204478672176244203333599330232023253251148603379196869931175734620005728861439645940262974865126347047608912252128419501280132008366193227417815338500590313796273084418540126338537806045572586010040257695730153109074733989969524024853379846600694056596162802203145947763750020170541594828221174946833911165283771923776915267991561271973846449570703351928003877075215061297974486760901263920890842026550604630497314154076786412603958355581075712250894293063082369201947627348960036807830865968749932553995179156023739674522504135622858538103640116569714650225013218547286863914105923550981452521534117574611469727424059355613955822197231717713798666892752664973155748231929255344962904877494626249059584),
(99,10903929019624222111638604955563050882474219745878844902999366205072408918878167992229736707511655053188208369275080906715706751883347293169996372259350165269128252212138299261437505599011063611445176226496137850941434262584263364599056285468529283738573375109494486137552728040226761998564071036242329207396039445788400045343269032683480321641246260870139037709167844721787722433851395743261515701604771208779120604490890768926120451395117989103465749440073382451005228102651876408477746637273517846867859702991747510823380067491098501365909327426059360028889847980624991074709502612366000412271819277316653271779587009605486899111021869131186626846814104014148595234567486396412608046565934439008355605041942914973410329183487541912485441189428268741073538616262879201929805443562467450799149590238990260086356654049587429030623136760578736253744705074505558398627096884119550868166336247085413003547805245641970754150150207067186060507195854332564257828360978952172749028254701272539521682328284778074263596091925559550869603907214155906337387036062699633130869224339311136586219121921803742211531671552336783001692276911576072575514587177487602951032046071136840074947102459904),
(79,1635258784204392394115804569501957417353629960357149436183551753676465616449382041899418993975003805372487041636012838996934240740876585107265182832641629813489193740942491896063936013484625999542198034751339074786480893205878744162089080235876666524074460375245409512095523986233730181300332524629586568805852057781332212170143131816153191750724601228784746346002405209304586281456540117148812644095697304427229260948183542549607417302857109466677263579718937134684780563362077986289920756307229960650793635519010668047073925495347663594522371624021487108494933602398599877327093231085714240210501420919435328155478699959863221291745672562949035394855081672953543514577671599506564682279926769243933339626029694518360310950988035525964927886753957246521908121575084515966359431682864607266958990472381559293157850763199995858828327780002966145341228709002229754785954290037862967137304267631972526122691598212417309608683483400482294128768),
(80,1797985978896215865806037026767598750004923899521369247228397975213393469256862105120730215736699366092388398075277106714154423891073015526077797316616757350456687454451731654555278245210135504549362690256315201416567010615086878961629375833511399166474784247544379311715323223453815442885324425018395307128180503438421319401704348007280924971641718632916669614021180676032921671425670736168349422108453748160592428158192862954780091621165301215736922164773480736182198858095015754043883689242242163510605717979717958894426557962796053058933165442474512949379251743695439196042939113478239635523339815266699015102703535979320408896629546660701088278979927575036265914420313657763763269855131236041144086750182486342981862159449723224313148756425646046318712746511870641076976132961881108170748178623058904187589277472439168865034719261055100305859972146145897159581749807342767337106854113630294809604791543482362704418385112398036347667480475541140992),
(92,5612860169602866293665276734140499578056712975384355808611685559606051146626051326788716543776310657570048718338679014968638908982731623920379744659833939110505605550453926869478275603542380016416130218524116685175227870447902858966443123586464242405482310770056319757498653032893526272513710950410992392222942054214497377869011381765522317711255057246320570273304017802832531308839723734763396132498035047203003929619381991267087497392737353272545178743236792178603420463545204757978846968600730862073879512853957095557469232538966391038233141230429620562822961060027061046947402029897865034151448600008897549148813337745333272219795982261015563893425316437039871491351700698116776625837334987430038429705618733252467320635295064560562384797773463260529127544894287044996218425305635377664874502006093965786684223694099602600451115800873341371316515674134779664055276139124384582952407614568384959460655035523749890076312465876431603849886563761594394500462738774360862124764741939335517389307956630831257180397233838121486926797890485794693668831520062612148100902465431087154709959561542704640),
(83,2389933360526177053186226815060127331068398791262945201993484094960337899126921476149985530172540221124123254074417496731456351289104345936931534499697046802527701983411037869422775193184198923994515885880665977959312386779070170462867011047485394634827218189848462371901374492107922032865468592436244187130459675608602654722968482618188537797589555537408807968905719303016454622291424149976683516211762721606433831629676323968694639099630184258011810319787276418204531118657056293212448376644807797718061682210807680113366314131381235473801723046397530748044167298289276955838718596025030712192131602609623274698906773600328193984651705059135927183010288481586658190821537589787274685088514345744521906844059363492458632675635247833819648893487363000233657030026829248291631303687110980748022675361329953935422231965517512111192653573938196307448238598408366759638267310186754840417167314505721927141554714834482286890037122185789381052086962062178899443573721265738263688568808703043680),
(82,2173631708492361208632296551599430483024101659884810799289911680842940404858924402928043912935353197192385935118905310064309052837508217475408018494980489822678446997523022610690672308888098178667460130710811875171016993803687754583092671201025319699701186256306093552945167077552293847778819050391663314695094261458020998199981469911079188535068881940134328074658048513123854644163331727110852446159706711184562676656052640572844812984914668040472750567759522668714951079525756354989801391469528594361422590697308830220485524733665358071192830805601133889945102926081572929858930417223344225789671955235783469644717810926528209911791102848936329460974654738809373081072502256759000278447711378550541883290695178248069536915899992982332226000748169140317953816823800747473582426812140325177071434303371806798936145071439486671635051312743229960086383235539256265266095740113615272865441118317552872382600859942637675230588169624534895152025538067472377801619077108046445532800),
(98,9917065538890569162253737050633826820709334282391343592314924342561713672702564816673762539413746008720528147673932045078922901236088329395396102683731479635657880923475362757531262572003652208279590409734908896417262061882614500867850531512966878375354383581007268918224132208907383159019635140266803070345378215269100763943425522899117880490498436173413517252135937774461166398290918664895614179468444228316458474558581094508567018702950531892882427277934710806044163858989259234570133149622531495180827391374512555646467235583649468957748901807251874603430723934213580432645366366191454154851771880232560576304138192670336637629853687968658610189468483618585216606310365499377851701478676876447266463755783285135060925066806563808388450662753022894809650294520530714077088426204274209199546000525921447563834024816249782739387701151418689562362055180880924240506507867169117647207869968868333936758777985266319747982196984194517167916245069579284816377385540804172828792011756813867354137928970027186345087891668917018214378745710195964724852734030168230880683446589771342078062749423742028872789875384284407659348734831011847477981789762541140261899044886260196352),
(80,1797986006211577395134528270887112043934925752884176488046365502303946855898223915534453520909244076192850484183888338594611031251028288722710920955177274169971894948239821945586740695116732631861961942238414802165599186298024167104247738937252051812137301222676067419053125580184952637824823806818004010743231373654833024283778526166773391664272686431587717737570313160294342610929605071602950499155413629972305255523907686419137327952220920639526901104457450467380364589554383797164467425528145270290743245869265750077862437809928120194500409609068005618376661611360498059716224115427101677754497884744586501594898204491500582323283198574871133375059403036812154347983780426935387674400770913744226120453600151118954514570164382929679641420563821088790234267250321253646059270211326685987457720488957596539249454195829483124785392892053787382413261531086562007229650858121702976332452179694994887101946877872928612533638292816519532008021738300928064),
(92,5612860158719290884987043911195369687341298556822445151472856799695171377400909970871572832680101386363493992034413558726594142239793746356296014683902160878012687028376409729324801374838401800924669113127921049679203971087299150994018790122965465618246836940991085579463187231426285632543733418691473614433340541884288331306279515152654150268645294629998730878259742068680625862166949109928278178065794313589274398687469179917721225637525250084833341600570317564122430545305385460279042344638805996240099288420195735155360226494817823884345213480545368015545626856744153322722822543072237159542996454415339976760554315863641010182200575873992582453675470027131984702410288014497077558111739417012453739286982130517106717898281339769760213361712244571046555023832709268824954516899148996749064896586223657592943968401558920549080921468882004274425285601187751773628153664420107556571138407165457047289483915565727595235485396524528058983339876412904355908566909361420240977485792582589721413320612543329148351627176443380048969566395405676544871016543421470596288598738454407719130562771360849792),
(90,4642849099129168895221640692237482023333624591645764915497465962740212752750197725815471556695242107012903508136756899722981338715488025140112915287366566315931868495847822946710893232728193064803839617716169298710980940173152111935609909253867347975175283388899596577381750254119392779742975729449940205313633089667488318248563776500513575256652850660774272262995168028753412993154480519249069497089077819558624057912654542319494554565055888305743166483804787303167359080411462455736069698710697746550633811072223971207900589175101792634870240942201974479890485642560135939861007529264417024245847713521033866815864990100087949488798817389806011061015815247996009701343245023711830120538675886754985926508274080809687237267020066243637374840294517544344134879758795696435743592190012025182538489296914041354877172661202633687441231546212826996669085362928367513949319009185585368874409942698500066826246234480395371447746864081440328679212368026459079740098787029527541477074808804311761707736345565176761497879385972596628151406607675332000114064051628526095072943559728),
(98,9917065457633727743767267288240228995230661521946245897892707366478313022632233874714386680777917671911123569258842902140122784708281650181349589440220818601081250112741589941475279710402143024798674295074298740851103315147777176610610569794399734606063114968967741381940043937599055019500653364971752960732256612137685688890200752522130899855444896128027500771993112476172036570440428619725237837811393445285072795138235652182395237579499585406986329928017447917521015566833744787927925304558303172659536285054682032738354695974503531201533351838844737279798398938108699407542339389566415824701408365248969862557442253097099528124100017738713939828196695143226611413803090670278571883833840339443319404481170647085365307204052081356189548667897970387123848712708273359132569626022185334738308514428437663862491801456636056742635401674930475277686298402131462613049055378515065140098066602335374863796737584861701928713103082911276908968149611330299233284788503045390476709889467729905550359067477125361244030955542817378675004341678739824908054529368891666636120067726301304577635705367784610433269112677024634174461649721885477643834557496196823339394427911966544384),
(80,1797985987373397030039631118353528370463198064224869561295869084350308679373485852335268269944276866626651394409046333071343263877648118985342283773897721617457940108792952163658733379659031373154741042234624029718474731948045040021811386337779188884702974137211406253007402095646534656921748707812860676651382443138770161773949751714202425215631027649507722473505782777326469423016447856512507303382236947794611879858555892895355082398535892736665607016629964302259395055373684495763103932573330718757781661519266052689688555812665203147564049641811527533787649776515570854257356903276443239588160750785098000965307354220783797668697649257922220594718047445310418963699286827315675580142454542311465827380307902802796444762419188298031441024783620920060461120409488308100310512607672229607710106201442050723398924126463129698229512253072184731824773100737744894975476151358055396963614763759227042668429305099509528426176645539312338363105671270643744),
(91,5104866549999026279822935880549636358492007466436541020635721429034437125485148853502898165983998328267926992534895973320747913470493243763522914193021596692919423386051533670398274274366092363511106399227343128316988721224777305197149222397262501941262175172425392169922955617372753653713149247922372535901962733054965078073654537788971761684241184121047584753384452534543316133390399290282800360637734450327994688364076195591375329009380330693833567957316661715067080267178587250560412345411294332129847834742976292959125966271687934385950670263365665123098776832806256308739144252735981797424167521909431194290371686525311397752139336146251921870841478855071336241533959602671177967708457623531015644484758848474912103796788085119858618118921192696980500613805452473596150001414529346171860083326755019471815278860431042723476586483903308576682652972841662329127883597664064322460948494335973662069587193439695492468967982620008528032965822236977374372697292704149545551311837221734657398215519949769209485163591035675820428221456692033329741697514306927743378535263798143685971904),
(89,4222646633562000893891888334625389531789248991433053360465479379942622369233823059754946133316815615970598578187109018191433817175162941628376077922440365263586844369837587082309304580605154638350907163905650486223398765864042678815451385657675614615466361287636156907984503582728090974009920142353803729814144084635073245996651148612137460453777501188371849157865558309671184051691763543050637244627808715614063585959687389677597186297687518515490530967738006353961948236130695133348947459502889646099996949107819002611197519244563947788869800485784844488176199951081760880247464172633024212249613745655610093715981065571725661204173946053977497872819720287321609194597940561808878939125748591891274391441153808040515688126436275821370223580352678666851536095266335874981058802341629543636936963017954215720534593912952008444471193388394961658341656175755186296437865390774722552608108979744488515205714372445661879720124937627697354851469883291081337553995185955459122441374223999805456139782528972600590951965604031492429388483962263136703962264651162003992),
(100,11988996407150277045842403221104125461973680448822752140795526633014955060976587733046845292517495858419681574814944758322761804631316663298869983240787976983564942373142358296669971081284856054014738054823196216675002658901677214876373373756849073265137545515998063995880103683596313294714370366427763518493763361159837059259248546271339133171534856056643509807819168861117326709609294141078527977714454519149142829655753553416356532168428222403838189952363906983252251178604418340459551729497217923660205557022033796193954502659988196816032702333778330641132667633515726930551739159761559908692770744384567031931682728541410791678425769163129387688949856850647155071111821675205348422581816305287692422409401191870560198799458959990079026152826436344335660074035688122124899573904782677513435621013620797180044736920775273413302231423930118407218051605082838013507463899063561226695259236701792001019017490795016370446055665685195005646831900620984899141305553845135640657896941297888490194201469545097898937845462646353210490747706748604800493852215878748440758581333536620898519590334038285223481938555596605432233021797682933977964560266699052024862718476082584883879160191127264025897216),
(80,1797985977954306847492182542086736533727334219895216097920620875373489591111116820735675644461793261843551849521625330309709380190958034116657965183257945341200962689267707418412997936543086097954811572348701213439987257891417237146542552400520682794870527087560661286898894743512150816163199472120777663072521893857587100476628073534235067018456330233834381727332636849033278606536437560497174311483170372883606749035870744093671174723944610131258155141698326881848438291033250153266689472793307010354247168604246799277853136216300874773403465587582720815130910948918080336104129082722070307941316313201900211379087369610768731656983045977932839773396445039952488390537551067529831645105694432046634323080724367236044390242121912328798279458647775514075701388932873848163088680114733112442837501688301592211669548236856478610242604469253367830601982194984372621195392006791643120812138899484642193010870526293131256188345687531340718843951543367375888),
(104,17521937912661505866129589616913278855682507179994113218603193208614156390372478329454687771658970467618953083153833329195847635595471935121566263920029200357016463885318647010792526047297770240276746342655942551295004649726709830998951855591728274591494320019880256693062130563444044783820883132781956220910044938395487869232815700879313565878921549112640314885765993602056382253756001227737011265855859349908290071621525983766234944234127972392616116819471368116904247729102666776720361097642629411492719893226058917955105612747223726485061685453431626542994249416791955102807265960401027879921660432183918009291778167762565032012928180198058523705768177708274028396802621261332126343637881497748587672306766247300872474592363864713734177856578744082356804487534077392806745428501092139552516802205775118237341827002056860433730629051045902591766499351714676013908383653716988164275329140619408295914820710607022073647616954284870473473422670933466141860751881233672700374327022652018063941222080826664259993134526878187901629428806096793388216854289670328210624660444313475420646273363240890352564544866147686207808444887735625247571876401389896915623231819068087038084613365461607479720736747072227648371244427804978412062267862476498912),
(100,11988996433668631631455444035877976077056849934165348935873443671202093017830717869675470143544776689374473739641471701242979528617496373624465547984528321752631710389237821151392488723898195344837749363061431978825734142802033239842617413447209986523597224047220372152519415088962985880712772454951427050423953309211040206141554572161727600899644417386373463621831607525711338700066299275061090280181914715595642473962647896866491590385052360331490462087842030132484131074124106860468638677519318744588292483235957828950098027144102510090442278253798699025487309598273718956860969830114360917997267119349605357003316812475831631053843226212762942687326540338525830733210034489176175833061022279344577440342528921634986671189086100235666566472333793849990672703593623798275814573856408700862460476459916702287408151302030550104608071760235926140752588528856031376356062777748120387245215628808804225418549641122289977341311493757188333030496958067639643071101380116149526340566424208205294445233208191161815170452819788351075646218351821540265629383386529117298657970431357556934080939240444554314424430017124100948835187120080884702503639942742284063801290489958522116918914096558924441667072),
(100,11988996412122468530617417771043114061691610151941767610611270168417339052496615072155970244758842238546070900334767045596142282317253109382949217688930010570566002968636100909364991324063931183331663499372175371253276863379072652269071820674591071611360093816066875890415378726396445547411265165832815093803553327998596385486755797571292252386785707101480390983504048147829593942726630085089404809270845621076463042656189923556033692529236474901764905125429762328931028671959342991489050154483304901042003789315007290150705277819321905796934696084699063078079019215169535220000417794171288899925091054562893555053863702491233660360110789515746049194384067538736921610143720799087976177472348677470692757632258021736351562826160642955601228339071838806937141127324319168303848033258218527171895531382691372649845034660495502795771256652819442189420574574069764978602256496806102029011868193799657977245803565462762079961038868856952718531917787293569872075201090576736332491234565727578431764721427230965750958030284748298798861630446982153287418349878620109154982175882916986872126961859852427201390530290995094261504991128469777830806633881401741440734564887812227271131168450645153187886208),
(80,1797985973244761756218458253953340615359402297730389366232996770885080046979932304935879331720551459452002077077914828928892438347612991682315805887938057203072473979505085045790130214985113460354846837405739805300743520863103335708908135431891429749954303562735288803844641067444958895783924854274736156283091619216995569827967234444251387919868981525997711354246063884886683198296432412489507815533637085428104183624528169692829220886648968828554429204232508171642959908863032982018482242903295156152479922146737172571935426418118710586323173560468317455802541535119335077027515172444883842117894094410301316585977377305761198651125744337938149362735643837277075270913838487301698485467694883066201890269145113598535281651979719246438067017142559914722760210303596738789724764655100669415453332720271392382702957540605543727464045086518718979958282476977295095625755624429837463595550800116010248406227407007668871106780660061827643768375661738266120),
(104,17521937882064175355919285131595800456546602329269932568503020676050720219227709819709067271041901231688334017882515580354769080241888821301020372312453265760007910203749701547154206981542897454660530994853986161009652524090077283819524839907634611351973822807372902944933071223255771277276940560570290805364748578994726314691904350584315847387861931556022367860066120971024007608599186815178012043134706917482483271055224052998046006896606877573626719656732930652224746663982237572507115234224514303669794606358520183122932702960498441006123285451376360964046286788034963980339263191351339338721886865067769624347811923327238415443401710779153347807272329666518668771122820498793109040038538996579605114794004054510491001481904246737859784244652400129838676080727971202484720670441798603451603729191789595356800381937663000016392923944675659020656950636467258545918904122250691909138274254127844057389474487940210450617899014837707413580129467099574916244252756765314914177830906312748823130769101028655372789798018262331814482199181344518170036261868001494453845140409682559220609721824063146773721047433485115114861846376916870046840874693792002081561255683592246784954036729627082648689153191619210495126140186014321376913413579456304112),
(101,13182040942941508400651396490811026022757187606981690171167055004455861420964704763920137080114729329871137278006713536073203332861621389723014251594256709273042843302983529176294017121896334009328445321513634917178043562765197528642526789212025212475584843136768403956193803935664258693838502701697137260682141259129484437566868460549559765777100665435157122764376445906648783544676742349987446278017871627292184523121392221019674829596771557904359212588654779514539303427190181445169271771340380847794724224022086661087375266829741808274621706024738679496217293826477579813791171159837562295385338279361393117238625647114994637097293205063569334316987698255919936835771749018394445204132014511530678292098897508333832192347519984082046209651692166323610509578514114005438218251924065435876661859330533317873183470943415912998739718968263236260156457753168488536509457241727065734749492242991547040649659767961457026555141472590249095860316739014880211267577948927791062155090981346385900063214214362500071138457764130554970367082019621394426870721777217700925727357218902354621417125368308039702338919495747080331929899192169085502561530519982931297796696463237968666289387677961824803017914831325012736),
(98,9917065390447335055752858296723574469658025404520199287447867757440971198615983472346178959734537461707867733376633494733842834988205749763462490545667235976127111915282980948181863971772079974789136428500962520622734104568952682419648127188833761661014685751291434185882559931189742087146382167275492889895035656963550892737737988767533019691982868712299958456559815435407493896489848988848512722243613294166567627535798875191584436321911289164917870512115672603424105445149267298756815667094568357107218524004790857596138690437611360098025003449534330177359432200318109744783052007959665384442538658204293761267565647973887541670605936003513066506370066252635590640244174514485279557407337973579766436400349091478835065762976722952565766965161700576400983869272514812236760381806921162188871535591200344321122636645959530469660969434950565656263867024549348230586680267922012957559373137963700002032266879917466832851310751265862091930056729119279545518004968686768333525199725393575651924751961994974040839086633102852427377604799461244745474057981440446219618858214195688243125900106454962586562105099704448173992086297302273122762954401437287047060957259421090688),
(79,1635258715028995515488217964145089374404194379653584847855432499835042783621807764154269944251818417078432578090727130359864264550683802688769228985288888717063427106195539880944589213170058566764097033806054588475429627242406728309680337420356627984837179335638029540909044333684564344037964747822894656465279477438957230670169371516790233219039333890866461704672106049090157601110689833678286701513064709613744767521641025718731373606847808467383824545324882680683819056412087620037073649253284695542466278003166277855707840911326509980261259752960291973401291890753356382192839157540048044187967951318362847395961178034764611237996211112959043459297369146950514730048308085399801321622263445772793761082579403873434658849996989417037544358421913906039428886146619110574652180785835743608503513963770797746250444095495750804085900822443301710401511210839832437235538399594461991585922691140168008087050911278443019755579627617166832040512),
(97,9019518427450629950726460108913259815308450050800215818846131448781744224198094986676743137261559767056034885731671316356179574102821982042749816841514540467572033150163890411828337940221463224974444056618263900641632156042281755621504712812667656534764101588864912007975179412414481573427519638183407783833839903271669974316752812583504954428651393910353212847655651858885394633525337925945629916900025836559269203450418448282106102202319178097546712211691906654857024466221793106489299313753789585893693799844648600425084627104158746119948545306524824233968470765267797259201289316364451474510337601925228832306696355615137182018218849306037510638349716998389894617389759436907054442976260730022431737217713060259701403721878244429195440530839151544936850645171604104639306214259293382783501593781990393941212434716376885352162277700090322137224881600395129787050822579834277352472625443912857435500817686061471582243840965397679691893751143401350326076970776680074761815554048104218527478005161049071308746090456309424793991582725178644454564495364655935893489423356168128678977858158629072730539852072844007924426848560660030155237435585456659216061440),
(93,6171404942956630242712592946013045211346310411350490681230422034992812175196800775875516740493884174471770301865821489181663256020257043186086407773200707593496234536268388808154075756202931442676957788024267457526339884661834777802206414044311041892101270167700337550757212303597980928663826443893159408968256506658817344265136307338242737080254451363281000684786317102402821665510352987755565471500959368414801818871418190862395887134252009776042809999708989607036921022544552079053653065211434667598440478251820631326473312876228628566095740202314249969246328826204614073972875216084809510407531522418322541146517587430250942042802424438556012662591766011658755676367179186345463154235734545427903417106951435249932342543264434748153278900359242485902237985797482230187304981850649000763692335830266773275774761066056547578036480284457202643386394206182573239328065665160252517206995734835257962061695736676328038501838038416490513256792210624133261858209456412481031598428004948891463460735681997352340783903636641951602049132039769322188603504345517805084035382475081881770779758812517172125322518315520),
(104,17521937866765510100814140135840703822964894515689900596952646304336402799607163523251870469841322144689516071878491204339830628778474907149046188384739909919964152520604564849724727474003999341577766330445485790735859436471458401304197566307287925066042755343531040180331561070563117548133016509818821822939667905485697449208463076871946243425166233755694243429363725276240492366326160053227759188839151334926528911951568518154519758939691895923957051553862326551136614406121418268909667407609207056419386496026017978321464713437621320718216505912202922008838597962097196740812701237240010785780470285164445840645468190067210231227004511695054755697065275083149397631936543965943338978544960184191259756754488611517214044594470328396398889107636574043955442483071960199909866129556010294160821032472875804604677580785240240742856483351763781888027793212773272418203291654314517888735220293370642399839671034514012142282986557417876551079721458089690631212500293724982169872889130572232696503179418978401856533423554208638697835307162520597320733568788923900625155270252682338811147866971674668699705092828564475482389895920924561101398154823577666747318063661984048713065930287814709898809259290529924914482705622970415798511892801003809272),
(101,13182040944595989902228017695751251925064193582967488557950128835727098662198590512648049481624959840149835879388185620367497393236663378464699367244874983979013685867330520580859993870388126017100981314048168031260905169658777457673712847095887940556646254347592451356887723836400542105821836780034341937110577958631910020250497380262766035236728009910229035406448315681028662064784880726503172674773460935836558974581939960112453529360484840670436707350894466729710122413678933880639511401662902949532983227785990370280738959579083097777855547468167240498493729959054375716910503608214958533381941317004154169807256458265785569147558230193113467954401566162306017125320149236586958370528058815336625634405304797547677277068358378061280834046817687974667720541580970243439147966432117288475453624688727287990624448034862058956505590188516315301390775294280112333202897419932979341828824997021148710810269709667842207477363156655015985891622286131363732732424574420294979595773874101333659615957513856432907980081021889587337677956728528883729730412640108919639386809817877528757768830761126674654835464934405077675139647195176676298239032668977767263617182657613323944306222771203118851825445302379303296),
(79,1635258713275516995538827051817877023629248751393438275725270503811555463156099798052118422514130234855782307128134035841117912574999308966855629947987374644903597729450405132109452213964305486191435298605936735345920386052738115055934940088017221186592988358928932949348159919965080678310883083085007633283020015669569106547632346511578387983387942851473043754261355245372963805982373079903648687530517954315495558462722562918958932710755934761938186064611366372858287617265009447965278181309839011134312301241196185186374681194110597461156017349573444375660326477720487104591063949581057816638480747044807927476994018526793208678404915804784172839018285809497913879041331716595278494071932057126766151967067195804360264324471019833129895528918910960341262269691700023384782801085303426340891585963439850661790507486142128289212480317217956265053967515068801039705196855068982310792161213364138659854920086442876873506119091895329632615712),
(98,9917065382149378112140333176956089857836095900192041694911052558862696568331218319917110850857391956825105643729412922502557162349415591619140784465624835686517540054103572199761566457399217594172924148108467407470375234266617772283367833118940603175969763056145010497751751229229589486745722156511151124521255640190821695690789075184162940236755141050263530448351345738466357339306269284564006022267514604947923236195610654903081295669567568117140502889959499247075626743586538092533169923079459292582788664209940189785065149352399590101863325396267867261176323349325032642820220171442325952940290677724974791897547475163821328170175961530559552267452693335347838757302336293940353262087860867115514101283209379704879746657080122891516137504476811113420868557900957818545197281421093837020054660135088201704629141080270116392498284441034555161949888483100576041840936920888255026096952551245106270270145609258762614836775175008414558095076572722666719439037218445345991830146957103023949703700468008593348331905242343547385201795714256534267399067808481029135057166864051217823900508226843411560885184510559110424671381070222583059965993580240385926982073116788845056),
(94,6785531490051685391219230080634704544570094414960854980183294203036050930623597411326216989733767642732807026627571185057987997398511625308553578841366971434362650100698861038730499261182331233716378868346741262359871696942193858712935697090573204788153505766418656277010042076291203624493431602567422501331056704222174956396206212062396527520966814291290490886003369699511797613329118535371562656039179884314157232536904015706854975198339542341139289429307748037075620341083188909103702963865751119452202906853924319510587418493810709326260136676011500019419479210239566330826020739513493296370778221822660010812766876396813345860140026642555785948640023936165668592932570499219746098580630256544166343534452234694431316517983333312019666002944429232927121290312794832094406219126611302678356035772401945263777434251329832923785156546858623090853396216800176959242944187827791187798763833706982291436582752743125749291548393833714984317791868677126646750472142344034986063829464610090237546690391691478471385470518691088939368411819093320208021974541233631076803791551915295076597578472887869287034616652426641475166464),
(87,3492891410875349766841565758448101270688678491712804594080382540236761124431803596075096726679665876285268054478862539254606787467543064641559135198939868379968602924122089697764093486966929611011634760611800593268487753174702053314431868093667458296107145364328331643235482180766246455717318172694402112229735885823866982271220336163382993034636033768002783621575392799781484448558946074790729573487804426469275229119331825697477115375738739436944819833204272497515838466734947665333792000391659361655382439003976828143180210831868336289337928418444760688064586960448896112385039753150522169537636438469323293113179647331014938576123483461400958186136919884475732145565752438659853414476954099217605114679305238849951019870089082496084412469490616935947861188458648659293762310725071849958686819441544415059109488678908290738320125502938643792132922120991225090853052828803605936453014231880487026294907023562810719573916517267733663027214408174471577569784099285747531103661697192284251372652482043026756592218640483033198319154279544),
(96,8203204213297030275222355189383151753123255271489871722289524995009814559170087764438348740344365284570809591876300232179691264590849924552970627847622360803347237065353627906517639551150812128820619183849607919216881532957927777974172045388665952875139169009320761435396520493677032009510401010283048858499665752963637869511392825216059941098024670712193265966822035091718074123601629614603567867480748463861296073131353986202782114159545472673964936969538194565292496117254747763535623528478555341536371264941357182854479450660720995464647008369208116822862919096688331551500585420789349256583214799938352532786293234800648502139108994140651450921411206974635569349331073283586722147925517291676284831531623694265561689994171803612232249546072354763755080101224758496746190527357127152502695452990587435487817701847366614658809941476880639743856128974608347280444048113995842792475088855891108643422872848340696382435428962441684950535714996834741124349438008896991448768736310895838250300148358977856147180968231535679613413351070905131507005320429912652591208266209971783358749596393801596794249298752359161023106939380961121403980048538624),
(77,1352654303867878597581102406496701856574289421795505185515948704866946974905960085240382162828189693143316785445823853285784489296992094372908623217906471679049077895336242830893454152724423413394046520138278868353527611918620043997264496736896660511215112413646934665859299140744231841609101905391051740541769003518461793282972623600450936083760902665055767132483477108760753935517733293407221568081317830728129299996705143165980928492729919557456613683958040921228289476210563357747912762522007689883219189513572894085944276089026559012564236749425922913018346903319170020220977151485765068432350068307274013479176621735036038629861952089404666372137097258536435954544126495605631995484009300832305527528130171243305363934280191480994923670875527495498558211509544924910274154051272393821203914615398413007937673136523524624256946958986170022506600606739161755197035946585498699127108226668562726423670222653259408),
(98,9917065379353327402880156770629329276864728421421700108305637236755973238943937678399871491964123933034229246117641250975820702909228657829641913069496335216101590906058390709825178186835245088839660358706640227485179007139748680288552296843524916907964081863378735695070019741336241520790469304441444413179656465496577987091091901811270622465982857928058518216845332576340216676149106240316610232093953935817664435910947497507131167403943737373903403653946303427186597929140976400053102955053592468909580533261326405106482386338397396955063911434452737457106915855168374934869108876490872354615682349481474997868105022641751417338364745250567025097778381892610844389275742307720049974272849763622316627638005082395641149283653654025177916263462415535295655350666086788966888324804223623386941255437811473968076843837936690240166623831846109830085166640689934969149630627205783615406106641923082167068823530240077628935276198953571938996244260586428321873113135148354959288607841243636666038497223128185806859628262577114421594804391868636632691579257614225786375953078393578507593903245992484868317804353652197554064733705342069156276329297502886500069175316461942016),
(94,6785531487829979614660508605049807502026109770023405392586951073440873722330163259874090903157867282676079465158924639832196525698806911371099070519200252424807871722763494569508295161925624829509740671269415190973853611169473936569337918528016717502525696124177017591610613421805145646420711481099779670219040893716802678924143130165984894602981670201728695132834231645433929087632896847625555296495781731925668419007620723165708007649420010193523398476522106653651446790290038337470645448670498366754819813934405930057711869565236518978389493128074831920089060943459183213803327879997584654242057745631231241743267746085618865816459901981202737100632376785231253280661987360871031798027985107915573465349469119518204109248111443130152530872166511853140456730418997745080919914835038769515771768508037615201015525262700198696242691959050418279507335543559943124755200443532535765416278428572523945403427012675796609816983956224794135652099496387055895952469772714267371213661446844415353947262136688007146928420558661972202181932344049182305108242854962791961192649298224220763703903121511321142941479743577828922257536),
(88,3840474720365782059316510457007578307207274521682943255135783104152151841957420281081026358305973526905746389486429964466009757105672283597935598507843389905044537463271276361974050755993089946295333798686400458883349818404013133648730330670405522122102123296238193101784279493674834381602718043628671067433079451352089431230845910989529380070675693112825509690258481565395542017734956135604379560132304623915708885808377130538174462630356227051268380828375450191499973522134831159036353766381257717884494174687799106445454810266878833840483735266299139089964448651032339546173481146227533660428108142403611743144079801178997739871660876761768534004896761650900347144471557942782176528795412295659257712441769199041065147808910963701183265073729098653361892309523516492463742518408526661442236438897641943935851114124592938167128742791607852429370364426294015500088498352297754389115884569403958942973241334567701683086672938258794030947786623549833327040173499158263557876695873417750548963765914182333730454087609054238648981256021202259750705724),
(97,9019518417245843910034981560567171298188626669048432353990987897619731529501398419513601802145309995185678598007873357381069434915708276460407407114560698825214962787190508517172545358443166997085151441558298185644301850305272300122736227876904184362556315232670696745395969005398444083941356001144993100629616968956497523146374468089503733141781503860178708470209730460050621244862586595945442467707155727517040272253539763169841657818249711535799563917058991319624752090325421348781795228740045003633276045253169507230920589672035614787368074386403223793861540403721673455025822596251922304989943849138064387977762697413829739711045875127770859600086998994056901772840579398306844043237229883053677283512040695236715020933108183828567575018096032823374169400323084156450406407594400802663458905428059263963365277577635297680728274528488366692824835826124888596963875413240594831498775626712943618309799409559722937258002025339571874709343711551250772624127605518062497516950528245208649362288742111250776996252196988504650199429215577733381239109567275224722625354440818713170747589634107933019963779492406125131748912126814521722030798651337375599316480),
(78,1487259135139346296879191305834855267396611947188907469856115036941350018506795707817747165750008320791826840603218271626641542762135439823852934501053646061360108341541300809725728003361923248177876341624035382976977627735971540857429933358868177704795168063556301912740136976146938257441250046128263122794552842491316303508483483384528551775542140516108714295195500144697657754071394004127011220520462798452049113127742107868281000006509552804013903503539558551203558112724557486085432493579186671876279965200426439501615980858134301368516607141394631025589107110542605851746145082728418849171287699661896218983610043654756631044861162594567236414395046262142147694851424897360942264613344853434311793426596977623755831643766576851811407830991787473061834217029945082491320096800314863696982661168634348303411340891425442630619105265627186920497829707788380047423012857008832600006920737489344603902729404708311570070552723272),
(99,10903928696526232148523091273099753044643591095731223793709789212863561092618304171974933467977839411534061743728726453398834574572877696410553797455816057611539156643557424731288004475845081035633497949422497074865065391680792681941889858558261938620571565794430671808324911851113062580191202068671671074656279462699264440026489363002138980412336721760165404787191536788719500788470913190733442441446804063535488894138505520541204434446668661068437045862550964237501442825617947117529536648161230227476626020161634331470386228484197051003922337510494109158577910557907425522896358860935399530194141013870277111357298483102242224385597219866868323934539765957410603222845864009744911628347136501617576298249232757037429245642963142043094147133788184900114131420637245205502276958126024833828868563039502217913745622016052949224623062906537110231065335043366354541619706891290820450276494490434980979602270573990769099838768025121539337071235438372594237260160763650737748718619850836642317115204226327758787764596678011813243019623710817876579819508210535473484770135556282495429257414288217164018073955526550547659166776167470174281070652126410335839446895560501855076185360317056),
(95,7460770770287848352636562053327489545643731930775129175942017331552731881625957450109893959945770181146371551669739379211208538211386519282800582679098849084586205646177677941852187261240929682478148961889572285355516276172050539598060547829327606233299310030580213523424204420314928886740565214894523390578768140500542646748979617457277022800015399534209751773370770318779179324856943311447292497060264514077525549065641042352193673174641152217569656163349592774468636225663693211200752394687777295232399240745132262904714201126954684708487738838427948861284782484780752936333759773648135076855213228523886331281166725188876334699678506714526480988712405093908569013163996413808381322777357346988113780768706352087535696263871868343120820208163559986783912033155653993603919610133044724032645921764346341680408506481456087536291685902628037006113209924798458102998866199806034052819597096543496952019456015977470509182302113632293647277652042897536025018962651171173467531748678449806030104290507617585634545712478427995004239107017077891763036283608405905832524314690385934409622525322619034578790287912707244791154221305020037184),
(82,2173631660714485424480772596521997190839706372693775675635481418719403505091868963580539346071625496064645162326930495581749823541769390062545606886207781572786205443755259657730672013036159737461833537021034835851843884624503111632454913712139505689507941426109370372100658107632874589979923702111689613670846938565046880574619995230005480493546174873155500348370712050381370309872890735429959946774825579389577784157880620212906331703699555624140647839952394368405234545541658158007572559256200488113033019656915478047271974588061362792060864385028810559592797958336574307394620592316900605889351437086920195216405072823987732004177363894843252132433604040606865348037706983260138961346588568280089423077466640067611721674969759078553233762232757627194438074283642989726889139008705220457168989513152919293037957900712727760760552632859992741271870439460604665592583994148354994129786305912271526599908247299864085484414551510858261929624255151711577466894284839534779706654),
(79,1635258712482807876680804215685101475790886710978811311356080401898022126837362152918472053310163656102894960180865806718135388762481960177050283667512552676299043831756960452470125516912644107443060584812250054743174123248916032786199048206884140892611045533877667783288094651067547055080556437291339648927551275338752970860890381895582611180521084422105776533640018156104338247103015914285497629571965510861551252354590044575841083406543670448894987806678815552977215208761816442867314584864981922995281953097920120986087751297579310114188207095285206279209409062801880853902589869820265585758883145600044450953631873915899226799096781126034277741780114423364976256603999715498895430193459996318046301847083306507070369501321217718052627426163564599114755728110517170159434794142860840950942353203234249489522174098056029807655078604691600930744927571728363909549257995735369982544474178758099958848003067067558184799092073282672703580720),
(98,9917065377269818648560737370869266319057055399488512895826672024992123872697281856451318005843351024162038422930477088570221733005124581793090955553407651292648003986806106316647552010267689995020092623964502177363919958798007585615180388786945520709201102805338166745183206835899378956725585198747519217029031110730915262350281852774195811966689394986266237649889660418289854422776543423305292359874919153108913639500778394297220161730462448655342365852224364475557089546514236983334504195962502309440835228987857585328393591035405414905070290592161128426139718307776421536526017750849788279126571956456222348916451620768345235928077663716119438059761266045144411293221218360756797503576226761932434843400969553051609677894371510412550445436870334037560304917599654241253447390088750561423934233918671769526259057256864249276620799015377783833545643759207742227356757669250858156099376718831639492324095270663451750982536125727982758232917013311025954747531696104753444671217319187950369738480792304105239082019017437569261561191560219419553288226253053334812233237640142029993123537356474359650288397493511855855458350342966722495705588409073906205803687227634493184),
(78,1487259134977027780485611977180413153146238796168904325220727745963437086821027962803252596575243316524083168494246642046151559169168845943499316616566763178012164460659380136643263100154416391312645765490715815311747462782505255052537621253447439412920002617581257232413872111163485886154341241607947279960162206281430096678383257466515741350938224208224592595571471976143698388384074352923711617092784626820874817907957707655266040766824191635572517705118736477849939107615995409969349981604632036509266438157351607826854074274129459793626588084320200344314379113836196139563554160492669151913480508259868900000932425672349324718507062557755826304775343090345962747060008492883881718677505559652559450054446127866784860605638686177668920022445161589826145428001384764989906684768880393652402079726302959144035196082762000377643493824160610605477467114889512300541211483606303175993954110914388992146571793033701988861189562276),
(99,10903928695633696264647547990509427957311749616551304748100323077193818455421362112446251842625892039766681162943537094430199999578099625939819772018796502388314798897439522218420273841536299952212100013459683751814244851950405161140692885349273425133940950426037435591760592826277062790573786555618876065819289313972921992624324013083278525944971074408114626654462359623434142309819943408791950108301273538267544939021543093126264256428022500256969470946895773740755578963637394269373769264422477782427804189866613894696272981449292236624726303128192825003203952053695866696620882038669325136561280227739628205903790172368319090066109005866446420598568103869455248078368767848144578112792460393734561665798176745896311492970353080008802127961402423677866143897105142483921287100548352921997177768981419376924737579122799779361696985809459530945717405398900013196207801404565076829778568550461656326129997244590603547505298035180856679126721957282635609787815048634227963534348943563158920586014390774023225871851696588771397986569328463409835395619862222247684180138748852768640067736451465491967751415364002917288959210915720856642388580947449713596503995810596448918091916647744),
(83,2389933285451113125270907487345368879425511323277134862754263052827888343998187358325825074146929499385449604592913667775016863178959328271919125653667471124221149155922968360137537894600319302556653296323716260258024256577328433054594348791527252518211738950621028008677779756383512013982908826124945600274728066745824095336802260134870309280157924386370394786292225398377266219498164957209150475080537611427778202504402549435536632744911709931688133487640037190935331823164019462890459078140097545024469296870108369642716869739531443015131105223324295995009752077786061471652044894105415176711839958205667475571682178248077542548874209448657469192051137024358370654222269991354977316727664826683886013299187003315823833442935756019676399149974845045046839878778063155513978562940528160233233561030251050569997651650208211301445952545597274753466301079458680144860877721008903499649889888339557367023308255509619591408284718600881494437350391178525782272673287565662218114834948985722511),
(80,1797985968666037361924559640490316805835024040070141154870028891521348545741280692352744027666566373793550909424307397030875967111027533760038706573043721513487246084274965271140379039871921088665924666926737591234873568027732307594090296991491482550281320773522919947707356214654294367442743535866342884751217771504040985654406304501647743382115707096296969049150857996978834525116418336111060628235467384381178697723124470708372825407149056016118577118188297689558666178876184804158045987701317577316633328322234139115212980683910673657820939033211768105347093814962540720857287946157589862897951698584127541164145825010904605146973923691192800995527526961554804207127082122553977827948114081063414046819952429662840870028581801280358614527060806594658458575550229839388412754329586547897756346488672393125816965477452141967217377328441115595333435077866615507724770246464965515371308494636339230333052247382646851306259362431231148910557541502555416),
(93,6171404935210883317445169316266648160621961847252025679081525353856682972904355444196362151935449009215678080451036132192422775021006305972445536670412003194703649777397823449219733791327990655749998389401927991466571598872769901426790246628425549425664208898386743772082934235040388732040502435083019338408087919849321055034304034936572739453905969313937716573175596830247066306996109426925659193876330232572467984334249639268320765465682625954170874420728481327765237911926917104512242929413789090233745856655751872246620162472228065605761427251564439766245346270065435449902608339298310344144871549737823271282673945351046437300227842026160517905492596866053667038920888919363134915400940915878227536148645656251739884545012318418287550226970220812965123684893743860971486756517492693401626583369704112704302255137217565206198208926074814583629200702555065563937023063852694308201632836606169536822563669321385912166080628218139852645777086443456972799944222294086324499690275751196612126593717917228317891545886643548571306205011464304458114456473444881378814434343829173500449826783456030881598832382848),
(81,1976906479090443151766535670780117027541044833563653020033491909714175298710472226640767862043766652684178239110117295761920047546615437303638811248737402745835810851748904073901902322959584476296793116246443312628222261866537469426130457521072967508049062179029896460657093260243239116036562860477632420998474686614739005967479194517350253377603591841597226123744690580722747654556832756734823515865535377779768396557271361784859893865645060197476789430470773957645615540153364189907467049423839887903855518053965468731674264571361754003971596747081832917901276887981506175850924196498704291789120277447706717948752266115513797542755046832229145354934092892360729727567977085339810251444245551997088154271250555540632599103287684279439418528255478284419493437068870785162215585526435458059150552922616480810340925310650079169022530343802083019088152131280870769575982097182021664802626489190937184483577301488634490193245879082502378105027623072369731428625158098),
(91,5104866514564802345017745729475049032704839907573920830679393738041255938035975790449479866972314098035829643821047418914810752381700870227875110427430926268469770448344518339998997674876805822998660018439933094021400611000476448945872207783470560250263476418029514741618854196116122785641670371218928863296619128038928322071322015703477791738609402249801343895657891575519212386830125975700823575252330617059353311095434606790268683452500825494218557216817566817107072893750082834748025672414648114961774676944809091656989685910812840145219293673155386026900927635328883166411670869693756790453176513351457743743383263736852500961637513037549693794544762109332349076407512952103423761146826810511241276265628184849979989949845699262467024355201440733275929488779443160513782588020041546444395176282003071215665707361900751602688389331938076574144424335990528094576936580637592709019387921972285766899917215908935087117000533556731595709412471158118545457753741765117600453905356184945877769434162644311127398185501558088445455959949996495150724947108784011244517391012967748873489936)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem mesh : Nets 24908083200 table 81 := by
  apply chains_sound (xs := samples)
  decide +kernel

def plan : Plan := ⟨17,table,81,6,14970,17030⟩

def test (m z : ℕ) := schedules plan m 50320000 0 50284999 z

theorem works (p : Seeds 24908083200) (m z : ℕ) (ok : test m z = true) : Small m := by
  have h : plan.goal 24908083200 m 50284999 50320000 :=
    schedules_sound (s := plan) (z := z) (n := 0) mesh p (by decide) ok
  intro R B a b c d
  dsimp only [Plan.goal,plan] at h
  exact h R B a b (by omega) (by omega)

def allSelected : ℕ := 639488150941811257453392076079954318456263746099532585718988375698497114361700698275875907381515357950768660977946216960116256491330688551139421989035397912368485050743224037472005509975948098135961565147563170057563218446309003713201344375829296054197273909917355796965334811497642479890716056524978410612794447949215881586885332794454038769759912475734477869802575272510251140574742837263928285017408394301514290554442599608238345553396033576295201694178733648963648293797768725909901837194646308706653125500478011909468078890651157149854183207716279347829570960527761053062763766219431188574998214700174888915118965369471029494092671661102375789498185238662487722162621692703432796038187918958113217538582300832111922122039745675300833773065617143874442709696698670836214604022334357076045220725393081949518516720846602265524269600955894505124177784303781758621122325563771064825694471188881921317756732685172811688826304619352680227166364635033488483703937575982075471107315915883082851518682743127797467870857233245733422077569902026695374387800593267097333891162070142518067393389410538373870150152064028656469151125466916154852568455648009921693140783190323155540271093723438678383837572556550334399289658479933615741931664426184468080525069400463519848013939613058814536734209813128624559319484439314518168340121358643953590752943140000088229854338636245411610435167156638741022386105458947083709676175499670538549350149296958803154220866364504472849514104534911908972792456676937386192749286605205399082834675989168506687823123801681702889913076517518664840234167770691879961712142149446349793413382406193871247269947847875562630619092339861491744979660620615666856426908998427922752235195630926792722004130660963095346137009102803243070580276911805409188776609994031521626638094559036874649612268524541685333556422257746380242741561612335780731269575398384292340951232125851143937750905654598317184697857429273813780183287395985687795829162360338027852846373096618161866302709960510907798246185927247821363552757386442482560469523167720498023455584728654784021807470954752138446103669525971273087564330158565073074069703217438377057158819166079118217256574933807913484520444491353973574367526647836570161251032043510859177813311363456384574303523093565367518399460178703882760607419456419316802485525847821379553014194270460510298063557907670451961751164711131599628931081873762534571162650784693021066563894366776486237989556450397158794158055028250391816207302691235991871794034266956115269496899377255580858496221892301717235042725605274471855366600672869822789425055941586549899553027821192402738718857622098248880121541968439151286287079777615748245057269344864681076812935923174356970885903134003320690781036071845808380963649768824246729546814852028181002910870079328331685595229248713160580418052924109347871885973094334804269337007706499799105426530488598667976805197225361042045669651714140031089407175897564192756047381086762243696395665216867735396170848222520604747151955212150518688489688189389281038087875457944440763005989553367776132400068272880007452656485959856565975233531102577712047727017489057015980900625604559097046395045837570642044624361890463574309158038535697353470246934340845816987111548385327089393242912950176192786801137030749515332057483236140666972603348284041391427692297726991537312561400463125004805596756345354293920129518122473107807693914419028856583933095711308587596203231132711209294606674966974905181838104960727688581351939899379009367864063629198097378057681508320327200475007227233458151101461521948326002069327623274565081085331520940195810870335041969006345084601075372601921166283530741695281948928884239964378086330840281024074787546587629292988887031031753555712165426269027793055832498339341572823921843443379418599891772338245667592118876873627061032536391622255736179084781746897650058233049088696980134259889865148797253711304150501877106208400848447909022951963438397720182169618523533699515161569352896142352809195713684283917086094450893087691462035444093573824083882065692264978119267771120573584666201477190843781285449495397094589271810457506865250847741350770748000408355963358793586065539107240277258990799367803878844805469545349695800993893788235371712013092635059422422194408345396342738931277721778621188714804473897319996121851848770327494675797575844336168353887379496355982047346810946447148475729842646548412253687137472493082456186329956897469923091410819053967636245710886353364954472505967148765585967854920783519005076443852573890866186783428463204637725447785589282833110905563491439658771141891942100665061881950628723503539534782162690667302698408050103929523716869724511282828067202371758164771594743484200176227013113446986343798428175545322183984385223169709380709207091662389339123877713412012665015823398059434852334220645299878540194859975217643453969103334167000036423286318162686921921168886880572995087846719587841255647524974983573775915546509287812590331961154058122303088218153654933923943112085282585963907935849022944490961291410189390732784031109345273897706372194947595325264713393655377492599120049460910390516525622290394588093558384330461262180450154134326734892845888757184551753158002188427941402021713377949480255765292818991376838860963429527293213422064474240150561507787621101670292722807157409946214080954113541597198296979051140495190113585932191229030964259061769453395451071949413077716439081259394265416157025650677215098215575078649059548598422564873203001714129417930182697834162723680147589542970573369685855574091080699584031744125488756847767774159942138216956153255861623742888029483536640230586001784677296087639107298753639018350793815369603598772058630198647835851318934063617428134671148106713090439507834629948406828265771288025001655494652647140444300017992856387603642020925341369184186795671257865202819216171606497238822916265975046573870752085497645651052710243188488281948990875720335007172233526080093888386820575046643715522761817935441284612696978212505529533857198198972512317207967471180409367591699115535085901838201470222821929473381449538047268353782751738789271071336051596211847284660748353519665902911762073025217734773979290737756042693115658675584392452368294064829333853519110079810349846844598351103901089151882735412942971575726574277629875491280264253076187156643826763315891691344170883637759804579962652627210604332499228956926049212070443893713000980413972947203212170325240233592785749402011929384805101816980933828359961790917482508565058246116598008167913943012833706044498706689785152360252233726359151368700197869442119611885694968198667862602124126565212519312368231045993245834325811208788069133391636455162273392917295946328225963554124674467004649032194305968898323392041670820606034031170406554906546757772052272542701870460638210617269465946652702437070268942742781739185365731886817530908268777814936430443306470380371962532404905691150065981057002672518865390656236264148490563767150492776417867773695462572466988350150651191803757297131697616955476083278419861422918215570938108482934356518319763534236753261497938217928946059748601627709365613997591749254342012606765682405145437313659970465080731003649007339145573679531109381211002588098461580528947510457361864185066590762741883900202720789319278236512729841274643287840815466908860344316793194299613261921458911642915831545216622203893886691124126101039313539222772727857198378934960279609103283869207621391741038189103209613660001123858663626321555345979328741320311902704739936986465490670275216705667658148812282101733989676370372631499860762943075683948340499047088707580208191646603891509096531130825563875870331548597069479933062458842669289052327311951338086319931296064687860643376438718086494422315454052808384194608248422860483477193712335309267807011504983180987852114260770112638775736908062906492561803584698256745931741786459874227789299732329394961498848683396155204334006201173936158236170060924352161988480645011795330604609571700382313912767610251041952935312208344172357735779286498076366292409082084304170032681348238462925925241382275519511943106075530284580401198092172473106514001914420846569124193973574675189526704223742486978761142746512681233875208524040411483970384940550592537590671211004266475403176216527452312867763863477861290128843934361279046083752483745434344054409348557730125684990751588150118219625866870360695780686501435731831014623048476789553633083111721611101829166470615101843091655464806199415475189426278385968526940295240232504108855190568648171058265417591300969971847937000875471132391046463642355431846375161731529644515349111653479484420107210461683954120065135682101967364883093158444007130364555741738127408869236237903077534763090292306758583207906459050569283907555426477974768994586413328637357721953370272765575988348530561346641412803797279072129910211358219089723316344379071014766097714481093087172890054791738061839004490819972520411293162291529747779980336672155231398774111949912371944850622670763102975225222247459823029719439823470324358670180802709640652286774577679781460446667490509344140686599841797686035110613540543580181607329208335753650935788622080182945247150419693378334226840456721476311376539233673266836005242662413497452993860762706361734236545115553044250452115905446378212996782572616849819020431581861870739189216160736563295400000257058946535243378801018267845048710903345598763070689560933308171840585810330324808650155329339596489709476179381822044718261148515177029095963987892384106137061385621698474817595869243822401292910393605759219020847342629173531751233235994467962022201993695055259812037446017340506214363191483974668099693716923024572560810428456039230462946273133563809826825054738023897422348287368464656957450246231145671313309479478295876680092650821357426673590267293863131264261681824417345342241964632669138395514399677325045647081528239027266773859416201173467278430964786609787435675815110949875595595450444950590479068105335612074382787678769940185136095718062601842223056545133654800179491710491270349537089015974027147863176489868454726411428705911027434681485089536722906427836023624996465139987322454020615899128693743268029007458454786701620816398117998977121949071320860615260848229452283022414321367816537178013636267422583347024088912344872111187170899748560679742959485108815696987037081082665529530349220929692084298170787818854996339012702042848329882644347773322478990532082254395665968613071460008028855110377476023726035679124961095866088239597216470211769383255797588811195546177689584086861559468648925583830113717062440639335413817818301709998512170644242823953510283807984717390433735378500069728015356663663519823811159843728275524547213191251658292459756779547221669703095371727108737647925043524987475028923583969677498927162334732801173042910004831764869496735018504808226404618683306225383895951471743753806436429038225799490074508666088862544034609828956335035672687449377256614744340819883074677344951614472520825823316044728987076136516065667843507455658313352808044303342220814826688670750814337409981643440859289149125012737531295516658175786007485324449220226299639922575093035478161857985433925683974007639592173106992214307956266244723969392905777724812485785977074180565004329253532804069892966506735483662201040570615515658923079998754996173921181297811280107162137025184476215667454423107516521687566167538304112719261247205864851440251119192834781740473383480375692038980131549691486113220851640881639929739401610867799456923904099985252531434516196515501699970409505836049671542648527564977398729474616654660945199445383719507439348873118804049848574189187559145028369295755988040886297093138848528557213160535920587369772684833765674177184135004056510509466337308737843283797277351214737840363437821501673923133144120355716464725534835781500591838446266362938793727265815937567449408981208169415487311174689230116412462951323708438274745464459601924357173192882520454983252473395218997559919217000174136669958683922520127883515587691204867093015624702742093252973333518801415324391469098393409485400101034189927688080829559417248435050846808068282091194327658532467832214912562569379557575257493636028358873495815139007964943072855611628069941506842092435005320075073455480681781547704233665063503682966005788082718945703047349484584578572253208038633159763311206248775591964200828280533734895306173819670842408641859041434429087357315043922639626431044620834212355290690676201141750555849178976178565609215527692585980471301728877037732549631290719756138819727382787800032230920842865759852445712461819522325893116647098710664790160196949358136257803119860853730314493551386442266357541095535989731701513989045314159394873650228079699407437720749320621095307470880529004185646194742556990749327751929845005549862193620199156499519243785059849289105401528407416960492091006606832616167585752557147454248788896423015644895990315002636939906320655670627232572912748678169913921212675781832170643171332276671534108709580381608641953868563242928420271919878768666962430186473247365165720984147912495694215756630837747335322434614778932676741797915117510764222938907992708366841775070327384420168676651386362288831910884160209125029486095043966518266594231553644426517429407703831471133495418075941701391379595898279103725659600505112096201945054610365357411532846563912806405486265362906210925498332232543151309147375404135093433686754530456816218096813151933898708982873262228727654609921793264809309681638233702024175283446586988397939489113511760982556743927238698260715402528754452483656948224326573105916550956977484947675503155184644475348586852422699877314244590284089726754188584990171444716332806926353139442711151616288720312719651780213238309505743032904259406677650215004835596560964161245708973241232572919115548843907280336881653408518848513498228649350406101196477866764219985120139945837874148894073419815178223691828318565157733180283202949401980026428465863899657410776024042516386738132240021531527725982364600261870384272092721428989740906868227684749757191029206248989796654619870871246867240163224201911325300798424332475178508724228781527700398093243835041313579233956926138047663779680142700707198907584474005503418076386766437046959086735203794209836394181663286332108117854388487593122458695947216175726396835087728775728993826553405679808475781503159052740479530163497396284635902708442814269621935183370062160964623925296111883959454417742999483930029987199845241191812350760011305006237191735043983848892945077438412547230058700656555517387056499082620761574346878190367821408534370908848050983087319002160415697992218684114850096462165273489270502371071211138317484455027855511551107742322480186755022872226223992580354425644868582202110537366904764228544050164486142576821798344146749889167973225853927601040254868385950393825256997297371506247419603919344933142049988843682670627652648619141130162294279417220287653964316390976320593451237208322517864049379268496563996932183506463239992032055339806336896421013551981217147888822623910618293263535716575224557806963909529730835660603671935278595321159340829275942253783851777384408206486439100772983218804030239325795537519247269092430223075378993302098876149984794661360047563875989023485238668330791804452378749694989154048597115639028661997077691848912292703287200790747886906331412378085848091486805333436922459840635135632023789744005322065801428849938414243778317715820524171470876553216146548207985843021456432104526293405540462483964662727032674488222320629307700691480923179117378402667812708408719773817766543475635681607109843919128326513033455199733536165589072030085402062246572572483487059405663542383324905042704847215661153064935190962658255602869319390199719211165445350836068289774310827606441026820737406045698915337012343716088512823407132628350765309928841775244309990289261505739312722878035593616461973219867265116325425142665094201118766678764364434190384151750571470249889448681716831914453703169380403499616672303377639643823156707591999619466671275044966387869607654293700446906026125762734069471063477028322715324780828047801569064790988941696487891434778097961721482866510054973226192546227851944663630817782841363969414396685776094770790712397875071350425370855675850765940072913638764514108248587187058352504617361694542152921899728958753170706741688350850587980171351990701851573895578089015341842896284680266858915002828114995682925856149938265611915924398965144469507994757361104043194582203613788073332379075147262279403914869794757294801338009710520083621509154016073847874334739849096752829831943339071859369951190248510983874904759897153504128399848179075467299330697694550884844972363195888911629985849461861507739010096563487267997895580245847603342917735652442669743819621686439340108286559823485098442528804873618668550268260095261881682455694554036628813266732529081582839925656708007212640385950242602362188207889738088863383034637447365916829645128161809175685177496049193253790439420764482382411575279367411246083804232960302279892930270461737460186030674988491482143219226032640496882468037394801033918585191809029009689344332916452464289683307704971770471790346456526443385224036617071693447687687351513453169006738321590737406127855034546265670473660507492477309182523992306323668574906836892265329526833795949425231647731503613823290158965968491619692635007862660481075405280042394792503641129526737882485768218720881673744129584013701067320696766459216923378098343197192938265162234077415584674200309998493769763861961232623487025804336473598072377552762229150785903726211298130132746521174437739977169292465324825061423030624566298768762270098408826513747931660927717612054583806043897288342185674985095130403488258653734271013739555068396320758995828740788345069865375808892332898783592337820353501433278258067358307371216232189897803410186650607039097700350577432025878645914396321942512698841882360625988825017579848409737972935078115339023141338648333414174215445416384409352130458376711634781524955096909361257386801473613426014028146381718299810737849991777652869066337745726986806067899604348399510924999528880236119662328424566272945042038798403976802954772027356831496908713478046748433915423013103945152757247830006149504613534187633940804014871628563046205139471092401410191097215865241208198923079826711457308705492062820930891089347110500137148986570150340348632229345633135392600630014284218081310796706119435533356331573605749303782393987516008729586465844174431159975268246187990021365858870603862327960759431282117659785343233924203705861097371662658858009420006142788104270105917330907175473951233225902457454536915839075972950940436055137029616789264100967872324489918819634232401884942071175186527356828282580992489743890761823138746880347109416623065339690439357734713991552649976234498696814615007886098617786866577232222115964514829278592946712882698147520756482151209086536355413118493308699995617989060874117649237421522538166482690993854876169216329580293364180962357553940603332673956271762866896394903318390467249897982184868430864590804013851774583674146914482832822265618585842990683607752232576696466707626044823969874754700456922075042289532076894352338539880027898135617029701436984531065055188849356356330577510388024919203021719123948719328803363179138587825829518022187446856396354503980993601435712497227919218018357835861013703013263808077813100451860259072236692082715030091362597476904953251712446129323473772845229195496160091586639420221380339123319483364796669432333273023015116866077467358851371756580778354644594388609925585004354027773453889678632019578582099609688678960970144232578295634996016210911648969366227475049321176867995945511349408582950295150508454683291055373632628350163880028989623440360276043918268718962028494062685044839814180740215689829692107902051135622522368637497679289077494472078946694853529398411495178383185408308959168115364638737015163014845005138103391494062542542666023133158721321097444816388011197880241268536262148889981267777078573172222522393539389535980249649256619457428088936377738539521747012228480753218985368368386051571371432571271467757761053535610048183336813048755113503143800318017428828028161832481947780693846727170856020615426134823052049275750626391301557253286943846031069597788107584845491330580680967667435666298160268851853655967982476833489763810649833105505413286189325263301340701494845198065235799022267171376335379225935099615459552044424619833014146605989453035450265588622709428811581544608557728087119757141102418692861259080222930441663143041255520987513960506898359989036588398726696094077753783216222113681748125760715982964562444842808368273394159142317325690498604850258939520606348025259084543860753727274034441637813688766181038563353834433801620495325932598822491926252017151562172062233542434092877125924398748256352577194320297881531179133212810780941431605725008978308868696214767523513671638822007322263406033015009707846412470426978272803296172028600404283752662862482285928430167722847193543290976577894766605556581238061664862825810097267883279191423475533065251138521039357765108595035586703347761071989297910944801131582867614847363112494093343944941169701992700564341282598268431535608520007791577413718943322765061157404326454103715595693428276987368925420690030991722387874820330643239504589972623109350724370276905233184208480163575015143792068927687985298623222438478926325565297583877483468136206404592187632745859119818726705670625264316600126883177771709431559471454961410338182470785001897782479233439761882316723654104554336253749745010258360870067032675305888327881432802690593270795959088361847708612103078614162511470225656428398765587404624277476200222508098163773831024099943983118880344631865667937023194407326753451313856440948546677555284840177079346105197523542948835622678867981345020202395942143371782725845605251817493426739111183141922415449827638993518611813663659662347211647198375784350160929078515360725307920620066506552030843425168933860364833440316852231752376457131692401188697896408523598017850618529213712466721648928767651430787125860367262890763576673187016451196944447380765768763072659719676602593892441367480003691214896134711535321232478752557574650457419677553001169097589381754878714784153618115582005347002771085992195056910690210377634538869917461417565703229151519737795302585989889139330842260348971823098236301180200673177977846624075187594815718975377669582197368862634949595665176846292253481885811199058448748341545470725184504518182748457677334269863362812326858384557912859853254187580726013936818371783747725814884689042459357288267114032162511581473839176477464984378692737888848763998317666879848247631502700371664299134749317064661620925151356104719709902165542906241102868302618838358069734429530664287175863799888532077034261578612575547042855287810836144275148786890224126776453379836933102316293031381202224830129539675230072911693169279997123690660465908840922825443641763700952818514978924719925796697123436672230975292927142003069728402697710779337903997423729744794519579554745028752475773272801045484524308311341632685050447841513212185621986633117348078548545564750856220559608698804793108554181602006831453111494280146209471531520234106876088962529344407395826212820621428331145167955983422802220975519260302663309472818406279639916358050378085738346624815594493148640530091193843877154829406140230067645357166466228434242874929015364998962582252705214720603728248911089944067061187507334341905646493274154047971774426868863355717287816836433152541946675522159661495885213339046929606989459937106667653700393446145030905083286315545619716938716078822278982225105335617050866350398669554658292293447690153173794118943173190086324179956968702720752181283884296931718036895805266698520795709678395741279317050403207055662942407617407587554284842821531820522703139680002631017124815731806626477439801492641161283820149401912438569334329899218356978943930615321978813451680462393850767987036880805125226429727439207082336960791688824927566415941126249941111560973147225049638339565811022980473049655542432977399404540391902851158388072517651600200491834834273926013953189684070417341657292816618268051769939060906581947180543675112498318226075319878642346593482023091180971206469807656821161365923180920813717221112357598299321339450769390070140885425924851935550552265490646683398245344781216208648206247549688245269140127301818157249226451299349745029240190558706334604786161166384308978556693231265476146047178361125147154327026733959850538726802397883243839617643300655095672602804667572106267199014034694525082888244122045535866565022914716943624130794811639212124938949483379925466162022929451063666749019877972916309597111087567536967123248235063927805928765224714988198536662594279280739415301050698040025809884418342247488605223621601255711067117242640322096850310814820115748241081980114670513734540071362442734065740090591128154637008428490441328717937858166502435866990198578511267865752113673505897823498395606094160087355376751610020616764448598347848744597682686635019280267939501797845138508751194660577965769033999758643085867778446533730630391173508288977719885713838227129812427063092645204762672819634471144184200707673753013313845782284677939997262986879368894571769795903400143342111657376837971195969093688457772174719255592109717600101133815739646937640706768213952683328222724422362213153036240326548467168135647336049975445806048855659989192203331212169067774555662976593622282642099093220161578712073200479294680030639840289878973292142292661822605188910146886532826753792102737215898914234824948141897336615692052063755637344994157176292309551525071202200486506201686763080588942463203546086462087595185405150520425435593522208800800715543578394164144634295885858734647301623868191360939424733521036907595583067061341206924008851493794873461788318153189729534645025182703317449735796434529121165884143173441737225462861706871429383704357958236540190716807466656799526211921929366649104839002425860861705290904790084636625215876290696944507223915615720246258575692579299073293886772735879884152913688599970018861839793670112475363353858154222811244986791727837810962802683833269801267448286512539176230035953651576286780208885684043137342061787347099120203194453914214788188119439316296372137936922047222679359358845216973739655095509331276274415600285661550226929896813839574575573857819434819521812328137754232307477215767297524325751167787125420762787168540737016687265373130596323271303820178424946444973337297909853443736265166070899485617277564723322282646796785672369071019757366169174279946523447501763199317761657788857719029992226899212970205134061076734026025433151948181319757326373130139875088631259154917082574490084616252524812572375149556657448125471745928851416848511998102901694735831377336561968731404367158363362167759845976657775331946097122872668055064804977625292201666915478798093625003422756402706804978341666773367675221810657889439653947417251051837068457245447716145878115402538861594993823871975250381323509711994553126362775221842671478551571096240530164015463993240442619035742306738945299673019766525973010358594233737134968264061430141441470205277565229010729078732467977919613924332098122943546119618142627527417598433111978434059870385333397611682997479774567008425491638911912451173863872567550409352988799784456315559336547314534222488309993369748463160368482252940092407121287716045257265604268996517637025415924920871120479863667616573198070499159625074646530738536146679104587856067031173277130034006847654397414892655956424052689852054498026005500946581367705570092654388055094341554607797279057260449733560078323265487167696880152200735169283653892379729456791669331756261426265636700154517079152945935803946212469587994383890255888425656059989796082654375925737630202797765772485679827325578506182712543625814952554105702200513227028653264265905415536124883877610076081689766306061083133562780708375999101352140804430467844582181113281432552602672003258681223441244833003557056109208071503205052667316470479783879268807829592688782902780298117536319686757676147355077030176940354820931083650764301210728090602392586941218224143241699765900361662932994628483473958643968035715685902926348763756354882927004320591317474120322786802052573864784433033289068285127045387585916145707247666698380118317974180772216000418821196967806060996130640830305160227074356089360853040778719679385040693367361816632191862712962479883033904167685187960659671026609870574639750631781276491377910222784240957785914108752570809594206960639373712415301519737473298514796095484904437443644288359242257810632401892961565407841070822999836355281852514370056140129566097926709027758777127358620162042164331056871485924324661442664235564798834229674073252683558384548601396878278101329053516957450826885322654295577734154467772953266676559869294656645859389883021116726199688995854060549312788071731197105790576563006791583379941536509812936215213456529223759761329507364739635473981977618469972557585706270792497831021401502757079044325446408501713552691130272572285009549143176413636217725869406081060520226648354947611925071460260438071861109654185951752728846581056777712904622329898278932664098087018562129475115870587243313491079925213310581812037451262518492137233921250943544836475767714388182067630840914447111688510169428930449692651541435907308302039204933831379140625405339894101311457939131350852207969559146507357772058173849749093489679961507870890239550680351980649311442314101812791352937272084836340005936476249011703277927719754355855072404674542206507303864549419330453588516704275603308764761773830665082073249104780757611850768194141153606750198472424984766896053520150615577381952012715912455112756585750375144088909444979273326397782572522502724644620394962223843202955243861932127605642723160228574555198658059201432400845936576994355336763837465482589843523482318816502907509275548977124679264732705441769613920906936412634627362464726737686114906306761448943659772034592779628036777194574337076514372857546196857778425779138696750586679546433959719104028078744346539985963975382421450252196853954182141986374320966227552599799329849552218037900303222465946715240353733328384464586935376082041151072104484483233216985731060887720324544372228706193670856409807010789348473086098275454827977477761940045543955825017138608134670191674105888984156692152276040144363386822931685699441737430686362213518824593714289103598380777373188217849116092788766317378415058050501256599025313907332681425399003532030842819704692780493065856620195292580992535860978197391309600810335138284747956715760579307104895488940804465752538248419134256737520267413764620888328165265184594628846827185958661131242147116509734348416931394944860630563689591785353928725897307796004840041797695561878637717504999183432235854686093861344647188294263705625213254389270251033889322191935632999877132464060413471170385252394183616021317274866267277544534235265031725276670162252918505206191548347012240203914695341507024985614106041264553903382102834409368396488543903166427472381786135663972938579625390470405069942137325895129622292030117495213582534108606645711948249836903447751152496859116651744033028673917668774142197474132689229114733511794608583027026628492536392131359379191420692649983963416376865705875750691552423596035789847006246504537646407126357537453691843732594201160273047197840115440478941422152072086513159090562619167598460147866641265794269826375922791095804486906395871832152369592761777690324942978459514557847653045436383006520488016457531877287146121480355897659500879876171020288492699409813958305428034733246341448078021709413980008828130630031842834195342199370848834563487236263639760047670812006713176524251920089609453450123098379253730305100329269905682788293750301612718501976223570676834719075571748974027180294707128720855504172893077831382586971692777778360039963301831544709517385897024707873199737397311501527140109962830852097488465807020496485189788254636776175463870463755675236608903055996216820570851007004549120483931957842479537445518601716810057563726036747159190086694913310731310745317566371997333423253664221572890304852500419460750571778756987193938063035954014297621208585150087711547524965887272922579446189406734923635792856412978894499099418259914212206770497625071283499454941973061128194570537426231551810111814199498183381931222525200689685928716148675925165180931819096787558821716180828913077992496637290512033662689654544424718821844386276112811970000224332468108600533062148071281653564422614851764849131901584320939477925900472588153575112966944407527139291930739286070305473926790029409317299934561620414480687656539426589297239141504182002676206239883848261075700015379902633374225434364184917237651670585053142639546166618098149960699186891987981629382748183940778174404447355968711677113922552105355018377791293624777575013883819101967609153095679797826163016842406798462634125378423932572102051520529522622367045590729692492671924961268237092774688790428156037223434272243705132364142296996948394875881268611213182411911767840048524421750209697159055560086630408081032297427243464632198116133071118849710286076348880377021749534944592620026803439123351970990820386226548179142334377130776865310389510190278609686846531619407533122744790700062710021148621888818396738841703307298010549372669195780414094528958351660355349193264541297790720593937665688744340273321124107644414864725630568625051951696657037348964957933273081696934525441938177613281697930995435642196661346779400943255438506600487920627187369978709557211568832850362376154560914532841067323340507534129301242566272238686101105616323904774103778156010835022169560661436349302627609773593419605485628962557609139202608410070885798636119407750962400051734094638281710898296269323202627905652773902845385215936696181424991182106753555430712007191341341290491779539145542739985016955641405143932918629872433906105239775223159143852503374673115949441788187467522964952940653454609098995202428285278814774188042030141659794632903922380746578612407332589334730378421536758701918340279134998074659172868561507192869805306219441045512779070656962700477515168506823914048888698439674858208241113158039517338860628230346131489750284876044920337615460757384753661172273670273355766631194680953376461391416393377183478665563986963435625966189356137930893184332651927233063317195370933540540450663804988006220137075582941681751175557223881529208748803647220746383388293607525144102675243498587191545553737146319733504408500152569545846321349205256018118341423485613533296374958467314367741818970897288986616052673167768460965523125137592551633231563221126979818393007202665214693004273071835441272658028979839317428718305909275726070294140633354178403273686144065624408989180939999217476010074919920655203755384428941448362386868267154563943921590986633403591331870030771496500494582229046976872215611132598128062806021910274228887401049968781445164313175081863571670953664543289256476127696266030494791762003277281017446998677524008027894828687531879833464132305579342154453255927662422108110196276684330319896010695286688989246573420689942447852280775896469076350599773930308396303294279696401422305881960657030374412545634627899307147317821975276498338759391019929333829191116433458221316795966220445181845910148128697918976548992712869976315349251153760675129822930366962310584334699333541141765703119281969661852173621678807093502051268487634292326051163677901173397751577066151025899502557643601023041148436498323269955709001698869195442418261930617519427309156539329983242013094337521905299129755514297777631441733011870128016171351334215319755444265872627861603314474402510782263914720875668870586661065875308828463642610547582665254724536879893499163543840494344320971255337053184278641574254071502104456887466926789097617598168644809301155408592689611745795591261026839561862223973367193532572137474687884679271290619019797348204457797626642716735166507364731998699190559326820441157208268711879631008520814410185019498606877160109828115987695697962157692272639566178942680410232632790801661722371965186297385317538607836046666515886204026873918295078096966815637028242124012501526202986261429174606724595096851465933983304052225089105208016215426511604825157906361302713140852729083536762766805734785784754604231102877891041247339619916210246058120364655611379158676571685690960993157540491954268961585315985442411689890405051826675409540325368222674936741920688138138874481870623954754063347772204836961521160784901900606602662676167209867588495522303926780876231824862342993586022756380670809343184088997974610906240409432401156201114788794092746147640694348663056759008439407118565947003532553978643672449520030140679981253686308547360899604287936432727562794671003589802253954539044181437307861125416610532759313522991160761251981072743233551700716998891156853316447460726062807015350313299664175836766144199373348149428941049572127308722952091397565080958372974047679623234540308108074953471900031488738063217183907068387911172710202999474495381285927241229784506305953118242867890933083132935885206087999503666870862941731347821339808808198399926027363784612884096876472069151187073748158983509105353883760249631712653969119112428230839999903751518568698299000794684462913803425894743497577060766607918629279449549070980444225848881839048958439145050505857858401105646414212349368923619369109391627094506415499073487726832589823681441128745607472022658076842499414030328895295074761678789528170826639609685881706421340679298245588109637573619295016699567225363351423185518875120134657638353213414718059238130163525528899182958843287236178133272750812274169097145484480355712533903423158767587772383846038652760582086825458674763270557034895463491267632860979720071773944680447048823888595102182770122183772372914160906269617312176699607534458798098769621518614604655902892768087157469869713615648951574388752313030809661795471343039054500819469942205847028699155030329355002845317198615861439521896466971590489426123199394384071160281228867083823806094918844113182599361347059189239147413124184139984609070765590923605641996209119907602902654218947710961092072543796067416554686591321232816008786771527385131070309167920178205407971483469257623722048657334573020496944826311055985622751409338523426972361986921953410515162340248574702995949099801520529112572339603108403020901836697171753725473497696275083245717618904639323171536182369393821828020915720001552435190613670800262937303024097203437375772916149915976776404057796175229106759819085255508246127877828193893113819720448107341298551000814955115638504275714023757991931891172114044485868744799170685743630746101008119551237745744273597082252169581712339881370241789376159976620284774527244737970654979978177366202711358924687182582672587721829491572644370603785732808792981313550875661130464488974386195775241790068080608406573585960347231490512425829712345670385289313336720761423312090486581281156573295022105747616263792225781593168456590959177617795207994774347776296481294573684384744218183854925698593933609773166288419155778461792502790788057635780215450808439924549300377329471447903057559220263859408575330678791873269990336407456672016434459612845570737114870628382513935292210005370285961103629517833744480490178863310766737510570529354498167453592052312695753005858816

def xs0 : List (ℕ × ℕ × ℕ) := [
(1535,130880,68319807122784195409348874),
(3063,122784,77843713514196685597272260),
(3835,114400,97639837353656017247537513),
(3965,97760,98238323797624762403653961),
(3966,64992,97639837353674157109291337),
(4015,125920,98835665971414730621847849),
(4061,96224,97639873819302737003940137),
(4092,32736,98238359551737931784276265),
(5118,65424,58797301963528958704453828),
(5503,130384,48823663514859647404705987),
(5879,122576,87058194224874710595815628),
(5886,65232,88566916952477350639708396),
(5999,126416,87666198909489749510850828),
(6071,121808,87212925221503575954917570),
(6107,112592,67865463532614854718884132),
(6125,94160,68468745706668664988993829),
(6591,129840,67712982885656529258694860),
(6909,97968,107311244198821575181207945),
(7007,128432,107306409999022558400743721),
(7147,110512,108209599910095939097069865),
(7158,57264,107613512263469004808268169),
(7295,130160,106706744391093429833042250),
(7549,97648,107311244198821570953349482),
(7639,120688,106706817466466331884521738),
(7646,63344,107311280520334962772945194),
(7659,110448,108509469893527785282210058),
(7839,127728,107006613518822633981348074),
(7855,125680,107009011739649812112869610),
(7983,125424,106555774796480769188251842),
(8051,105968,107909765824909492731775210),
(8093,95216,108509470609600673843251498),
(8122,48112,107613548729115724564670762)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept0 (p : Seeds 24908083200) : Valid (fields xs0) :=
  fields_sound (test:=test) (works p) xs0 (by decide +kernel)

def xs32 : List (ℕ × ℕ × ℕ) := [
(8135,116720,77536907275754569861794082),
(8142,59376,77839138442427848856275203),
(8177,73712,108212034461550919344457994),
(8703,130824,68619602886964542818486477),
(9199,126856,68315121221877127422150921),
(9211,114568,78593277796759388437088461),
(9919,129736,87666162443861169548560685),
(10109,97736,87666198909579357561293005),
(10206,63432,68468745706668667203594500),
(10229,90056,88566952706572375997548749),
(10975,128680,58797338131938657038870624),
(11134,64936,78593277796777524205201613),
(11197,97192,68468745413935238965995780),
(11517,97896,97639837353674159189395757),
(11583,129384,96733106091042348092377293),
(11703,121704,96884331634305419129235650),
(11710,64360,68166550852537327988353251),
(11727,124776,67864319690367646406650114),
(11763,106344,58192913574785786586704164),
(11899,113896,97936091342939023889139981),
(12007,118504,98235923860943153709713613),
(12026,48872,98238359551737929703631053),
(12111,124392,96884368964643282239465730),
(12135,118248,96884368964643288816134434),
(12187,111592,96884369689687644383324451),
(12246,55272,77839138442427848856021284),
(12265,77800,98540627616385363558271181),
(12266,45032,98540627616385363558279373),
(13039,126616,116680419300816809343322505),
(13182,64920,117581137487919587944835465),
(13231,125848,116680418584797230185056553),
(13263,124824,116680455910560581676173705)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept32 (p : Seeds 24908083200) : Valid (fields xs32) :=
  fields_sound (test:=test) (works p) xs32 (by decide +kernel)

def xs64 : List (ℕ × ℕ × ℕ) := [
(13287,118680,116075992568515442116675849),
(13299,106392,117284919108598278857689545),
(13308,32664,116680455910668333817039209),
(13535,128600,116678020791776840803944778),
(13566,65112,116378187557772379653957930),
(13757,97112,116680418584869250344159530),
(13803,110424,117581135772082751648827690),
(13806,61272,116680455910668333816490314),
(13811,106328,117582353401289214516267306),
(13949,97496,116680419300906406790826282),
(14073,81624,116982687365571984734816554),
(14139,113112,116980288428617481680587018),
(14167,120280,118480710112345672403388682),
(14173,95704,116982686649462801753704714),
(14238,62424,116680492376243587464309034),
(14310,53208,117883441162546861229222186),
(14328,16344,117883441162583145113479466),
(14583,122424,117581099585659752101972267),
(14703,126264,116075956102832981856766251),
(14767,125752,116680418584797230185056555),
(14813,96056,116680455910632599688317259),
(14842,48952,117582353401325500547475723),
(14911,129208,116378150948010450547640619),
(15067,112312,106404585723332292064602317),
(15070,63160,116680455910632593313245483),
(15093,89784,117582353401307354377750795),
(15211,110008,117581135488355973044111595),
(15221,89528,117284918392596841641543979),
(15255,119736,67864357317925492871506210),
(15278,60344,118180876738710924866627819),
(15289,80824,117284955430147950332873003),
(15340,28600,78140225766853915243555077)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept64 (p : Seeds 24908083200) : Valid (fields xs64) :=
  fields_sound (test:=test) (works p) xs64 (by decide +kernel)

def xs96 : List (ℕ × ℕ × ℕ) := [
(15483,113784,117280085336641776500869419),
(15547,113272,107311243482783849920334093),
(15595,110200,117581135772082749635561739),
(15707,111992,116982686649444657731471595),
(15734,56696,117284918392596837413955883),
(15759,123768,116680492376189159558351147),
(15845,85880,117883441162546857001355563),
(15864,16248,117883441162583140885621035),
(15927,121080,116227218246904094161725634),
(15959,120056,116227218539620477754501314),
(15982,60664,117581135492895306866501899),
(16060,31480,97488868772391216716818724),
(16077,91896,107160275041129551076370624),
(16114,40696,108212034177841732926056653),
(16158,61944,106858044599500629729716515),
(16173,92664,107160275766173908791306432),
(16291,101368,87209531322302209726196005),
(16308,23544,118185672189662423617390827),
(16330,43000,118185709371327623021472043),
(16337,71672,118185709371345764963060011),
(17375,128900,78291009448402770244143310),
(17855,129860,68319807122784183061317898),
(17917,98116,58797301963511914059385028),
(18047,130244,87962416433144182431287502),
(18411,110532,88562193158352838692178126),
(18422,57284,88566952706572375997819086),
(18941,98084,58797301963494873776638212),
(18942,65316,68919509768352943557593262),
(19183,126628,58192875947210895477033154),
(19325,97700,78293482032597170554931435),
(19387,113572,77541518952748203526965539),
(19707,114276,58192912696601449220917475)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept96 (p : Seeds 24908083200) : Valid (fields xs96) :=
  fields_sound (test:=test) (works p) xs96 (by decide +kernel)

def xs128 : List (ℕ × ℕ × ℕ) := [
(19823,126308,96733142556653342243965134),
(19927,120676,67864319690367648620988674),
(20157,96996,97639836493539387727415502),
(20187,112356,97639873819284589022546217),
(20214,57060,98238359551719787761772750),
(20255,127460,96884368235077730496530626),
(20339,105956,96884368964643288816142628),
(20345,81380,98238359268028745365326030),
(20405,89060,98838100662392226526267657),
(20410,48100,78744651783154933825915073),
(20430,59364,98535831030580080796772526),
(20453,85988,98540627616367221616412878),
(20987,114452,58192839486033681963927844),
(21215,128660,58192875942673760745261250),
(21311,129428,78291009732111948475533518),
(21486,61332,68166514395846119701727525),
(21493,90004,78893184678129645221071052),
(21743,126548,58192912696584404576094434),
(21855,128340,29324715603105185856866566),
(21981,96084,68771013334485622526167168),
(22005,89940,68914675453649478510758090),
(22010,48980,68771013334485629169682625),
(22139,113876,88264684641906794027026638),
(22206,64212,88264684358215751630858446),
(22253,93908,88562193158334690710538444),
(22387,105940,77536906838888357066819876),
(22396,32212,88566952278766137204295854),
(22415,123860,77536907275737520787540258),
(22457,80852,78442420616464610052131077),
(22471,116692,77536907275737527431317794),
(22486,55252,77839138442410804278315300),
(22516,24532,78744651783121403217807554)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept128 (p : Seeds 24908083200) : Valid (fields xs128) :=
  fields_sound (test:=test) (works p) xs128 (by decide +kernel)

def xs160 : List (ℕ × ℕ × ℕ) := [
(22779,114228,58190588118600738940504259),
(22847,129332,106706744391093419230365966),
(22910,64820,107009012455758997174364430),
(22999,120628,67864356295625965349488834),
(23015,118580,67864356295625967564081346),
(23135,128180,107006613946629418504161518),
(23165,97460,107009012455758992946497742),
(23223,121524,107607460578561125344872654),
(23230,64180,107009011739721830124497102),
(23343,125364,106555774796480769188022466),
(23383,120244,106555775233329935257553090),
(23387,112052,77535763140773379193817379),
(23454,62388,77837994600180633967380739),
(23484,31668,78442457221757570322647234),
(23501,92084,108207237731612304417491150),
(23523,102324,67864357317925499447920965),
(23671,121972,106706781000855333572446414),
(23711,127604,106706743247214287647148238),
(23804,32372,107311280520424564515686606),
(23867,113012,106555774796463726824900803),
(23869,96628,107311242910862422782249166),
(23959,119668,108507072100524969364293898),
(23975,117620,106700951406284666845268234),
(23982,60276,107005544044464943334697226),
(24011,108404,108209598770737999328315598),
(24041,77684,108212034461532775322224846),
(24050,40820,98540627616403501406759118),
(24126,63732,87510581451498401555925251),
(24167,118004,106555811982703448718690498),
(24219,111348,106555812419552612506519811),
(24270,59124,106858043874456276376865059),
(24275,104180,106555812419552619083188516)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept160 (p : Seeds 24908083200) : Valid (fields xs160) :=
  fields_sound (test:=test) (works p) xs160 (by decide +kernel)

def xs192 : List (ℕ × ℕ × ℕ) := [
(24281,79604,108209635812863628295801038),
(24298,44788,108212034177823588836714702),
(24305,73460,88718326256136345423038592),
(24359,117236,87209531322302205297019138),
(24363,109044,87209531322302205297019171),
(24397,91636,107003219470950242641512682),
(24405,87540,108963220434065335154133258),
(24410,46580,88113864215506179751004353),
(24422,52724,87510582185567555207678245),
(24492,27636,87812813352240836416751909),
(24498,39924,108514265200399819549714606),
(25311,128652,126349427492809064424933737),
(25341,97932,126351825857823450791414121),
(25407,129420,126049557937273058842904969),
(25503,127884,126349427065002275674523977),
(25527,121740,125747362087863778931132713),
(25533,97164,126651695701589828364667241),
(25594,49036,126654094210719404954495369),
(25854,65100,126049594402919793498286410),
(25951,128332,126349427492809062344558954),
(25979,113996,125747362803900943900895562),
(26087,118604,126049631012681709920192842),
(26299,113356,126651695701571686489917834),
(26333,95948,126351862467549626710886698),
(26343,118476,126049631012681703545112874),
(26471,118220,127252505151820043394746634),
(26492,32204,126654093494682237904898346),
(26542,60364,128154514750531621866187018),
(26571,108492,127554773500176663735437578),
(26579,104396,125747436023424772384262410),
(26588,30668,127857042560138311231883562),
(26601,77772,127556028311120344018585898)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept192 (p : Seeds 24908083200) : Valid (fields xs192) :=
  fields_sound (test:=test) (works p) xs192 (by decide +kernel)

def xs224 : List (ℕ × ℕ × ℕ) := [
(26815,129580,126049557937273063070763371),
(26871,122412,127252506286691973575477547),
(26878,65068,126952672485215267678857515),
(26975,128300,126049557077120707945040171),
(27115,110380,127252542473114977417300267),
(27132,32556,127253760246472912244590891),
(27247,126124,125747362803865207692347691),
(27255,122028,126049594402919782894799147),
(27379,106156,127253760246419036241398059),
(27454,63916,126651695129667847243442475),
(27483,112044,126654093494592075803658539),
(27501,93612,127252542333521528830298411),
(27559,117676,128154477424697356168726763),
(27577,80812,78442457221740527892416704),
(27598,59308,77837994600163593818851587),
(27605,87980,127554810681895739209287947),
(27759,126060,125747362803865203464489291),
(27863,120428,127553557005842126954563883),
(27966,63852,126651695129667847310551339),
(28021,89452,127253759818612799394023723),
(28055,119660,125747436023353304194763051),
(28062,62316,126049667478256961488709931),
(28075,109420,127854644478833659025295627),
(28077,93036,127854644478869391006238955),
(28086,56172,126049667478292693469399275),
(28103,116588,127852245974297294408780043),
(28121,79724,127554810681913881218255147),
(28122,46956,127554810681913881218525483),
(28140,28524,127556028311120341938751787),
(28221,96492,126651694990073851048102187),
(28247,120044,125898624952422320928811202),
(28253,95468,97488868191444995923364000)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept224 (p : Seeds 24908083200) : Valid (fields xs224) :=
  fields_sound (test:=test) (works p) xs224 (by decide +kernel)

def xs256 : List (ℕ × ℕ × ℕ) := [
(28254,62700,126200856263210790146631875),
(28267,109804,127252542049776606136240395),
(28303,123628,125898625389271486864124098),
(28342,56044,126956361559257647372577035),
(28378,46828,127554810398187102546700523),
(28380,30444,127554810398187102546708747),
(28389,85740,127258593302391687260145963),
(28390,52972,87510581748701344627804453),
(28401,73452,127556028171544487618152715),
(28431,123372,87209531322285160585087266),
(28467,104940,87209531322285162866788644),
(28515,101868,87209531322285165081381157),
(28530,40428,88416095526277604391110849),
(28557,91116,87812813352223791839299776),
(28799,130076,126650404276434505886599436),
(29047,122140,127252506286691971495364876),
(29118,64284,126351825141786283741817132),
(29150,63260,126049631012645975792838956),
(29165,93980,127554774495472739662694700),
(29371,113308,126952672201487935090460940),
(29391,124572,127553557866012069971364140),
(29430,56988,127253760246454770369833260),
(29501,96668,126651695129667847243434252),
(29531,112028,126654093494592075803658540),
(29547,109980,127252542333503386888440108),
(29653,87964,127554810681895739209287948),
(29657,79772,127554810681913881151146252),
(29883,113244,126952672201487935157569836),
(29903,124508,127553557866012067890989356),
(29941,89692,127253760246454766141704492),
(29945,81500,127253760246472908083562796),
(29999,125276,116075954958971438164887758)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept256 (p : Seeds 24908083200) : Valid (fields xs256) :=
  fields_sound (test:=test) (works p) xs256 (by decide +kernel)

def xs288 : List (ℕ × ℕ × ℕ) := [
(30076,32092,126654093494682231529556236),
(30103,119644,118180839840718625983957198),
(30107,111452,126654130820355421053913450),
(30140,31580,126353079236586687727962316),
(30194,40796,127556028311138483880339724),
(30239,127196,125898624366971959342106818),
(30318,60636,127252542049812340264151276),
(30325,89308,117284917820674860520048846),
(30379,109276,116227218976469645971278051),
(30381,92892,87811669217259643601537216),
(30387,105180,116227218976469645971278084),
(30421,87772,117883403841251927206922446),
(30426,46812,117883403841270069149051086),
(30518,55772,77838032227738480432236836),
(30522,47580,88113900676666898375100609),
(30542,58844,77838032227738484794312995),
(30565,85468,88718363154128637796141184),
(30577,73180,88416132131570557883369664),
(30613,87004,118183273680550986821667022),
(30629,84956,118185672189626137585912014),
(30690,36828,127857116072396132673661228),
(30927,124476,127553557866012065810614572),
(30941,95804,126351862467549622550137132),
(31097,81212,126654093494682231596648716),
(31133,95036,116680492376243579210434827),
(31155,105276,125747436023389034095610060),
(31162,47932,126654130820445578793593132),
(31193,79676,127554810681913879137880300),
(31206,53052,127556028311102200063732012),
(31217,73532,126956362275384968067680556),
(31354,48316,116982686221692851004647630),
(31383,119484,116227218976435011287894274)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept288 (p : Seeds 24908083200) : Valid (fields xs288) :=
  fields_sound (test:=test) (works p) xs288 (by decide +kernel)

def xs320 : List (ℕ × ℕ × ℕ) := [
(31405,92860,116831681453896755272337568),
(31462,52924,106858043874387554752645413),
(31465,77500,127258593302409824974407980),
(31515,111036,126654167285984005243799851),
(31527,117180,128152116385535918942193899),
(31566,58812,126046162601387653799373099),
(31602,40380,126956398740995960138901771),
(31627,107452,118180875603803262705207502),
(31685,83900,127857116072359294806264108),
(31698,38844,127857116072377986503944492),
(31714,36796,127258630340050543864457484),
(31791,125052,126200892863983101514188992),
(31799,120956,126200892863983103728781504),
(31806,63612,126503124174771570799118529),
(31823,124028,126200893156717077293271232),
(31853,93308,127252541910200751882766604),
(31929,80508,126805356071010401603389600),
(31955,104060,127554810402672010543499532),
(31962,46716,127554810402708294427224332),
(31974,52860,106855719296421479088507173),
(32023,119164,126200893886282629103061184),
(32053,88444,107764774704762284190320800),
(32099,101756,116227256162692327582320933),
(32106,44412,98389770143391244078401729),
(32285,94460,116831719509313612928370912),
(32313,80124,117133950675986894137444544),
(32339,103676,96880974921326725787404580),
(32406,54012,97183206232115195072334116),
(32421,84732,128756689840647460161849609),
(32426,43772,128756689840665602103978281),
(32451,100092,116227257031851882097002918),
(32553,76284,128756689556974007805282537)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept320 (p : Seeds 24908083200) : Valid (fields xs320) :=
  fields_sound (test:=test) (works p) xs320 (by decide +kernel)

def xs352 : List (ℕ × ℕ × ℕ) := [
(32582,50684,97183206232115197286926630),
(32585,75260,128156985916180098137721068),
(32646,50172,126200894611327006480632199),
(32657,70652,128159384281140610649033003),
(33727,129922,78291009732111954582440143),
(34557,97986,88264684641924944223275215),
(34683,114114,88264684641906800201042127),
(34775,120770,67865463532614852503791876),
(34781,96194,78145981867023372607416580),
(34791,118722,88562156120767093236041903),
(34798,61378,88562193158370980634306735),
(35326,65314,58495070796821601425680676),
(35582,65186,58495107402114552837564611),
(35647,129442,78291009732111948408424655),
(35803,112546,67865463532597814502746403),
(35821,94114,68468745706651622558525701),
(36087,122466,97936054017140494333118671),
(36191,128354,97337568572989004234361039),
(36271,125794,67864319397633668479838402),
(36286,64354,97639836493539389807798479),
(36345,81762,98238359551701098144753871),
(36463,126178,96733142556653340163852495),
(36511,127714,97635003158378744250894543),
(36535,121570,97936054021644091947223247),
(36687,124386,96884368964643282239482114),
(36725,89570,98238359268010601275984079),
(36766,62434,97791063333822660718487713),
(36779,109538,77536907275754567646701859),
(36781,93154,97327053937753236789791017),
(36811,108514,77536907275754569861294371),
(36850,40930,98240831852223147756497193),
(37371,114450,58192839486033681963673892)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept352 (p : Seeds 24908083200) : Valid (fields xs352) :=
  fields_sound (test:=test) (works p) xs352 (by decide +kernel)

def xs384 : List (ℕ × ℕ × ℕ) := [
(37373,98066,58797301963495423532460260),
(37374,65298,58495070796822149034010916),
(37599,128658,58495106965265934376626368),
(37615,126610,58192875947193850831956163),
(37757,97682,78593277796741240388602031),
(37815,121746,78588518108946398518184111),
(38135,122450,58192912696584404643211458),
(38303,127826,67864319393113028569721090),
(38375,118610,67864319690350606257875202),
(38495,128210,87666161583726393992677551),
(38587,113362,88264684358197609688991951),
(38715,113106,87210600787566928606914787),
(38774,56786,87515193862561191087696164),
(38823,117714,77839138442410795285735717),
(38859,108498,77536907275737527431063843),
(38874,47058,78442420616464610119248134),
(38886,53202,77839138442410804278061349),
(38897,73682,78744651783086761755904262),
(39163,114226,107608678491494368897665231),
(39279,126258,106404549257685565864954063),
(39375,124722,67864356295625963134642370),
(39414,57138,68166587606414436781648100),
(39550,64690,107009012455758992946768079),
(39583,127666,106706743247214287580039375),
(39655,118450,107909691889349594562693327),
(39662,61106,107909728926953479813474511),
(39795,105906,77535763140773381408155940),
(39854,60338,77837994600180636181719299),
(39865,80818,78442457221757570322393280),
(39893,87986,108211997279831291967310031),
(39898,47026,78442457221757572536985793),
(40119,121458,107607460578561123264497871)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept384 (p : Seeds 24908083200) : Valid (fields xs384) :=
  fields_sound (test:=test) (works p) xs384 (by decide +kernel)

def xs416 : List (ℕ × ℕ × ℕ) := [
(40157,95858,107311280520334952504756522),
(40171,110194,107909728926935335791233231),
(40181,89714,107909766252752005342693674),
(40186,48754,97639873819392338881423535),
(40247,121202,107607460583082317225396431),
(40314,48498,107613511403352375288146127),
(40347,111474,107308955802686372039100682),
(40371,105330,106555775958339667079588132),
(40509,96498,107311242771268428667291855),
(40563,105714,106555811982703448718698756),
(40599,119538,106555812419552612506528002),
(40630,56050,106858043874456269867313412),
(40633,80626,97791099794949303340230848),
(40653,91890,107160275041129551076387008),
(40662,55026,106858043874456276376873252),
(40665,79602,108211996852007465081112751),
(40719,123378,87209531322302200867842274),
(40731,111090,87209531322302203082434851),
(40750,59890,87510582185567552993093923),
(40757,88562,88416095526294640110463168),
(40787,103922,87209531322302207511619876),
(40805,85490,88718326692967914675759266),
(40809,77298,98395562853322620146936003),
(41599,130186,48519107770169172031563971),
(41823,128394,78291009448402762056861903),
(41949,96138,68468745706635132031592708),
(41974,57226,68166514395846671739250980),
(42111,130122,48516783480415886775544003),
(42423,121674,67864319397583091012315330),
(42427,113482,67864319397599583686224099),
(42462,63306,68166550857006840607271139),
(42477,94026,68468782311894005294147776)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept416 (p : Seeds 24908083200) : Valid (fields xs416) :=
  fields_sound (test:=test) (works p) xs416 (by decide +kernel)

def xs448 : List (ℕ × ℕ × ℕ) := [
(42483,106314,67864319690333563827382564),
(42615,122058,88264647460223452748187855),
(42655,127690,87962416009823397229365455),
(42731,110282,88562193158352830572005581),
(42742,57034,88566952706572367743428783),
(42799,125386,77536906546154926614636770),
(42813,96714,78442420031014800570575040),
(42814,63946,77839138001058583975160035),
(42957,92106,78140189305659100551571750),
(42970,47050,78442420616447569836501286),
(43247,126506,58190588118567201621518530),
(43383,122154,38843053372300722637760806),
(43390,64810,39142923355697382503868678),
(43453,97066,68466457585291549673629888),
(43483,112426,67864356295608922919004387),
(43703,121514,38843053809114704266783015),
(43763,106154,48516821549308359141878055),
(43823,125354,77535762848022356622436578),
(43897,81322,78442456784891359742257312),
(43919,123818,78140225766836866035345600),
(43962,48042,78442457221740527892162753),
(43975,116650,77535763289375128895744258),
(43982,59306,77837994600163593818597635),
(44003,102314,77535763289375128895744293),
(44017,73642,78744688244298616730413216),
(44158,64618,97936091342957157509769423),
(44191,127594,97635003158378740224362703),
(44275,106090,98238359551701639779846349),
(44319,127338,97635002874651961552537807),
(44395,109930,98238321942176331552262319),
(44397,93546,98238321942194473494120623),
(44501,87914,98535868068165818065619149)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept448 (p : Seeds 24908083200) : Valid (fields xs448) :=
  fields_sound (test:=test) (works p) xs448 (by decide +kernel)

def xs480 : List (ℕ × ℕ × ℕ) := [
(44518,53098,98540627616367213429139661),
(44522,44906,98540627616385355370997965),
(44603,112874,96882044237990253513271587),
(44637,95466,87812812910888613899266240),
(44638,62698,97184275697379913953044707),
(44717,92906,97488868772374174286342368),
(44718,60138,87510581748701344560441635),
(44743,116458,87209531029568781488351490),
(44761,79594,97791099794932260977109184),
(44854,55786,87510582185550510562863396),
(44883,103914,87209531322285165081389348),
(44947,103402,87209531322285167295719716),
(44953,78826,88113864215472646861203648),
(44965,84970,98838136276928442143606989),
(45295,126490,116075956102832988232108303),
(45375,129306,116378150948010452628015375),
(45471,127770,116378149804131325205547215),
(45495,121626,116378186841735210456320207),
(45550,61210,117883367650325323671152847),
(45757,96922,116680418584869243968817359),
(45783,120474,116075992568479705908660431),
(45818,48794,117582353401325496319617231),
(45934,60826,78140262223511034240035009),
(45941,89498,117284918392596841641543951),
(45946,48538,116982686649534821913077967),
(45979,111514,67863213043332716036483299),
(45982,62362,78140262516227419913447617),
(46057,77722,117587187173281979886209385),
(46175,128090,116075918777069628351596751),
(46255,125530,116680418584797226024306959),
(46299,112218,116075992568479703828555983),
(46329,81498,117582353401325494239234255)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept480 (p : Seeds 24908083200) : Valid (fields xs480) :=
  fields_sound (test:=test) (works p) xs480 (by decide +kernel)

def xs512 : List (ℕ × ℕ × ℕ) := [
(46415,124250,116680455050425808066971855),
(46429,95578,116982686649462799673329871),
(46430,62810,116982686649462799673600207),
(46451,105818,117284918392578695471827215),
(46522,47962,117284955430147939998378282),
(46550,55130,117883403836748325432338639),
(46639,125146,87207206298462721811278050),
(46654,63706,87509437609251193243691267),
(46699,109786,117581135492859572738590927),
(46735,123610,87207206595682707179170050),
(46749,94938,87811669217259641386952896),
(46773,88794,88416131694721385170069664),
(46819,102106,116227218976469652480846117),
(46871,119258,87207206744301494949505250),
(46887,117210,87207206744301497164097794),
(46937,79322,88113900676666900589701312),
(46990,58330,77838032227738487008651555),
(47017,76762,118185672189644279528032463),
(47045,83930,118185709371327067158743338),
(47199,128058,116075918777069628418705615),
(47215,126010,106706781000819595350902991),
(47294,64058,116378186841735204215482575),
(47341,93754,117581135772100889497045199),
(47422,63802,116378186413893237467801775),
(47481,81210,117582353261731498044164303),
(47539,105274,116076029034126423853926603),
(47573,87866,108211997279831287941040335),
(47587,102202,48516859172379657200331079),
(47725,93370,116831681161180371679307936),
(47734,56506,117582352977986577430489295),
(47737,81082,117582352978004719372339407),
(47759,123578,116529450143108285920307392)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept512 (p : Seeds 24908083200) : Valid (fields xs512) :=
  fields_sound (test:=test) (works p) xs512 (by decide +kernel)

def xs544 : List (ℕ × ℕ × ℕ) := [
(47795,105146,116227218976435011355011332),
(47833,79546,117883403841270067068405967),
(47843,102074,116227218976435017864309029),
(47845,85690,117883440734722476333074699),
(47901,94650,116831682323056300794177828),
(47923,104890,116227219701479379873950052),
(47943,116154,116529450868152643500501286),
(47949,91578,116831682323056300794177830),
(48022,54202,116529450868152661149870404),
(48037,84922,118185672189626133626751243),
(48067,100282,116227219701479386450356646),
(48159,127098,106553487395679046374910178),
(48245,89210,117284917681063272138672335),
(48295,117370,116227255581727966994491618),
(48334,59002,106855719296421479088515331),
(48342,54906,106855719296421479088515332),
(48427,108922,116227256162692325367736611),
(48429,92538,116831718784269257360926912),
(48455,116090,116227256162692327582329122),
(48462,58746,97183205939381214931183875),
(48533,86906,108509505656648143784118477),
(48550,52090,116529487329365606643919141),
(48561,72570,107764774704762293115545792),
(48585,75642,118185709087618430428776683),
(48593,71546,98692001165915245908699232),
(48715,107770,96880974921326725787412771),
(48742,52474,97183206232115192857749797),
(48779,107258,96880974921326728002005283),
(48849,71418,98692001602746824020043968),
(48993,69114,98389770436107636596664512),
(49030,50170,116529488054409973082483079),
(49655,122630,58192839485999597036103972)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept544 (p : Seeds 24908083200) : Valid (fields xs544) :=
  fields_sound (test:=test) (works p) xs544 (by decide +kernel)

def xs576 : List (ℕ × ℕ × ℕ) := [
(49662,65286,68919509768371081472911534),
(49911,122502,135721001103952017118726537),
(49915,114310,135418769504933169602259305),
(50031,126342,135721001103916278762965385),
(50046,64902,136023232847086050631494057),
(50110,64390,136323102402622051985664393),
(50163,106374,136625371471501297127524873),
(50415,126534,135418769504897437621569898),
(50551,122182,135721001103952010743384426),
(50651,112454,135419986273934492195645706),
(50669,94022,136023269312732781058197866),
(50681,81734,136325500767636438351874410),
(50877,96966,136323102402622049905281418),
(50910,63174,136023269312697042702707050),
(50991,125382,136023231414939700600244522),
(51037,95686,136023268596659879880689962),
(51099,111558,136325537377272460692687242),
(51125,89030,136627769120424642522122698),
(51143,116678,135418842724456998152194346),
(51171,102342,137227435156231476126681418),
(51391,129574,136321811121581917650553163),
(51423,128550,135720963778152933646403883),
(51579,113958,136624079186229347277605163),
(51691,110374,136923949030032010814949675),
(51831,122022,135721001103952006515788075),
(51927,120486,137226144298512660106316075),
(51957,89766,136926347395010111217338667),
(52062,62886,136023268596659879880960299),
(52111,123814,77535763289358081969219874),
(52139,109478,137527231915636978881661227),
(52149,88998,136627769120424642522122635),
(52185,79782,137226217382946106919618859)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept576 (p : Seeds 24908083200) : Valid (fields xs576) :=
  fields_sound (test:=test) (works p) xs576 (by decide +kernel)

def xs608 : List (ℕ × ℕ × ℕ) := [
(52198,53158,77837994600146551388367141),
(52287,129126,135720964638305276155922763),
(52461,93798,136923949030050148596058411),
(52583,118118,135721036997676762263980299),
(52589,93542,136923948890438560147573035),
(52598,56678,136926347111300922651191595),
(52637,95078,137527232775825057531562315),
(52659,105318,135418842724421259796711723),
(52686,59238,137226180201227027217918219),
(52827,111846,87209530880932946925709603),
(52829,95462,97488868191410363454580928),
(52907,109286,87209531029534142510000419),
(52921,80614,136627768404423205306239275),
(52942,59110,137226180061633030955477259),
(52963,102118,87209531029534146872076581),
(53015,119270,87209531322268118221973794),
(53043,104934,87209531322268120436566308),
(53193,75750,137529703220915189637450027),
(53201,71654,137529703220933331579308331),
(53439,129558,136321811121581917650553132),
(53599,128278,135720963778152931566029100),
(53739,110358,136923949030032010814949644),
(53871,126102,135418769504897431313336652),
(54047,127382,136020833338210120506018092),
(54119,118166,77838031056803124924246208),
(54137,81302,136325500051599271302531372),
(54171,111510,77535799894633441195059459),
(54189,93078,137527231915655118676035884),
(54221,92054,137226180201227029298284812),
(54230,55190,137226217382927964978030892),
(54397,97366,136624079186247482911230252),
(54491,112214,135419986273934488035158220)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept608 (p : Seeds 24908083200) : Valid (fields xs608) :=
  fields_sound (test:=test) (works p) xs608 (by decide +kernel)

def xs640 : List (ℕ × ℕ × ℕ) := [
(54515,106070,136926347394991967195105580),
(54518,56918,136926347395010109136972076),
(54590,63830,136023231414976534306892044),
(54615,120150,135721036997641028136077580),
(54635,109910,136923948890420418205714732),
(54699,109398,137527231915636976801286444),
(54709,88918,136627769120424636280998314),
(54734,59222,137226180201227027217918188),
(54839,121046,136621680258337019193198828),
(54927,123606,87207206595665664748939522),
(54958,60118,87509438050569324324317475),
(54997,87766,137226217243316374448900396),
(55013,85718,136927638676049695796627756),
(55017,77526,137227434728425786887637260),
(55085,92630,138128152762352308329384204),
(55097,80342,88113900676649855944878272),
(55118,58838,87509438199188112094652675),
(55125,87510,137828319388646644505381162),
(55187,103382,87207206744284459163052324),
(55193,78806,88113900676649858226579648),
(55422,64566,136023232847086040095664460),
(55471,125494,135721000387879107552610604),
(55485,96822,136023231986933689197529388),
(55541,89654,136926347395010107056589100),
(55669,89398,136926347111300922718292268),
(55707,111414,135418842724385523655272747),
(55734,56118,135722254338600061751560396),
(55763,104246,137226217382909818875152684),
(55785,77622,137227435156267753702426924),
(55867,112822,136323101546972740423518476),
(55915,109750,136923948606693637453515020),
(55987,105142,106555812419466850666408228)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept640 (p : Seeds 24908083200) : Valid (fields xs640) :=
  fields_sound (test:=test) (works p) xs640 (by decide +kernel)

def xs672 : List (ℕ × ℕ × ℕ) := [
(56014,59062,137226180061633028875102444),
(56025,79542,137226217243334514310383916),
(56093,94646,136023342388051805026126123),
(56139,107958,137825921023703728475867404),
(56199,115638,135418879190103720123713740),
(56213,86966,137528448409989649215523052),
(56289,69558,137529703220951471440791852),
(56414,62582,106855719147803238859401475),
(56430,60534,136923948611232973356280076),
(56441,81014,136625369899886838608824620),
(56519,116342,106553488129731161958770978),
(56591,123254,135872300299084472210262208),
(56606,61814,136174531465757751271852225),
(56665,79222,107462543682187161847326912),
(56689,73078,136930036469088776874887404),
(56739,101238,96880974772708492202076453),
(56745,76662,137528485307981948165294316),
(56773,83830,137232268212186532879010092),
(56847,123126,96880974921309678860888354),
(56933,85238,98389770436090585173846208),
(56997,84726,138429276989185210970802441),
(57155,99830,96880974921309689933850918),
(57225,74742,137830790982172284447099180),
(57567,128526,135720963778152933646403885),
(57711,126222,135418769504897431246227757),
(57787,113422,136624079046635353162647853),
(57845,89870,136926347395010113297451309),
(58031,125582,135721000387879111713360141),
(58046,64142,136023231986933695505770797),
(58093,93838,136923949030050148528949517),
(58221,93582,136023268596695614008854797),
(58227,105870,136926347111265192751139117)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept672 (p : Seeds 24908083200) : Valid (fields xs672) :=
  fields_sound (test:=test) (works p) xs672 (by decide +kernel)

def xs704 : List (ℕ × ℕ × ℕ) := [
(58263,119694,77836887219076552160045248),
(58269,95118,78137937938226711780518080),
(58318,59278,137226180201227029298293005),
(58341,85902,137227435156232025882495277),
(58345,77710,137227435156267757862914349),
(58555,113230,135418768788895996244158733),
(58613,89678,136926347395010109136963885),
(58655,127310,136020833338210118425643277),
(58717,95566,136023268596659873505609965),
(58734,60750,136923948890438560147581197),
(58767,123726,135722254338563777799915725),
(58827,108366,127554773500176661655062735),
(58939,112846,136323101546972742503893261),
(58959,124110,87207243196455018613565698),
(59001,81102,136926346971707476144556301),
(59035,111310,87207243200958618308045059),
(59091,104142,125898625389271495655155972),
(59189,88526,88411446370310816030648480),
(59211,107982,77535837378093144228882691),
(59271,115662,77535837378093146443475202),
(59313,72654,137830717469951298792065293),
(59345,71630,137529703220933331579308301),
(59515,113710,136624079186229341036480813),
(59517,97326,136624079186247482978339117),
(59623,118318,137226143870670691345369357),
(59641,81454,136926347395028248998447373),
(59703,121134,136621680542063797932132653),
(59806,62254,135722254338581919809431757),
(59822,60206,135722254338600061751290061),
(59853,91950,127554773500194801516546255),
(59859,104238,137226217382909818875152685),
(59963,112814,136323101546972740423518477)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept704 (p : Seeds 24908083200) : Valid (fields xs704) :=
  fields_sound (test:=test) (works p) xs704 (by decide +kernel)

def xs736 : List (ℕ × ℕ × ℕ) := [
(59995,111790,126654093066767694934051023),
(60014,60590,127252542049812338183776463),
(60061,94894,136023305062288457762605261),
(60077,92846,136023305062306599704725709),
(60109,91822,127554773360600807401588943),
(60189,94638,136023342388051802945751339),
(60203,108974,77535837814942308016711971),
(60205,92590,128154514750531609518147851),
(60231,116142,77535837814942310231304450),
(60299,107438,77535837814942312445896963),
(60495,124014,135872299569518922614810784),
(60597,88686,98087575145144707928680608),
(60619,108142,96878650046106034434074915),
(60711,117102,125898662575494164247079138),
(60729,80238,97785344127072628947675328),
(60755,103790,125898662575494166461671684),
(60897,69486,137529703081357475178613005),
(60958,61678,126200894611326989032352003),
(60967,116974,87207244371859341414361346),
(61033,77038,98389807041383538733213856),
(61041,72942,98087575586479885935831232),
(61077,86766,138428059504129122767210793),
(61253,83438,137830753656338016602425549),
(61345,68590,137830790982190974131505451),
(61563,113694,136624079186229341103589677),
(61685,89630,136926347395010107123697965),
(61789,95518,136325500051527244902041869),
(61839,123678,135722254338563775786649805),
(61881,80670,136325537377362610110859565),
(61895,116510,127553555726855008698239183),
(61907,104222,137226217382909818942261549),
(62007,120990,136621680258337017179932941)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept736 (p : Seeds 24908083200) : Valid (fields xs736) :=
  fields_sound (test:=test) (works p) xs736 (by decide +kernel)

def xs768 : List (ℕ × ℕ × ℕ) := [
(62045,95390,126654093066803426981578959),
(62046,62622,126654093066803426981587151),
(62095,123550,125898625389219811964610818),
(62119,117406,125898625389219814246312194),
(62155,108190,137226180061597294814300429),
(62193,73374,136627768404495219157371149),
(62265,80286,136326754146381531265632461),
(62279,116126,135721110933202021655513293),
(62371,101278,77535838684101864745462117),
(62525,96350,136323101407379291836516589),
(62567,117854,135872299569501882466281664),
(62615,119390,126200893449416420670171328),
(62681,79454,127554810402708292346841295),
(62771,104798,125898662575459529630804260),
(62819,101726,116227256162623612400560517),
(62825,77150,136930036469070632852654317),
(62833,73054,136627804870106211161475277),
(62861,90974,126503125052921280124807360),
(62917,83806,137232268212186530798635309),
(63053,91358,138128152334510335407950029),
(63059,103646,135570069713305743538891108),
(63243,106974,135570069713305750115559747),
(63425,67550,137232305249863531424909581),
(63535,124990,136174567625194889061705888),
(63549,96318,136323101267767703388031213),
(63603,105534,116224931143322356783114532),
(63639,119358,135872336611626407560325280),
(63659,109118,116224931291941144486340899),
(63759,123198,135570105737669516386740482),
(63819,107838,135570105737669523030255875),
(63845,85310,108061213593796974583867584),
(63909,84798,137528485312484998104221965)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept768 (p : Seeds 24908083200) : Valid (fields xs768) :=
  fields_sound (test:=test) (works p) xs768 (by decide +kernel)

def xs800 : List (ℕ × ℕ × ℕ) := [
(64023,118974,135570106174518682456008962),
(64053,88254,117436218592017185060284608),
(64071,115902,135872337485307151808047296),
(64147,103102,125898699761716848072714532),
(64177,72382,127107624860755521835755680),
(64337,71102,137830753660877902328105229),
(64393,74686,137534536132736914224318701),
(64539,110718,125898700630876387286837571),
(64597,87166,138428058517839710835198157),
(64653,90750,126503162964222949772093696),
(64737,69246,127409856752473158612281504),
(64781,90494,107156881141928182633064640),
(64899,99198,125898700630876400439912871),
(65059,100606,106552418664466445225290053),
(65157,82686,138133022009233421009684717),
(65161,74494,138133022009233970765236461),
(65297,70142,138133059190953048386832685),
(66557,98177,78593277796777530378946736),
(66943,130369,48521432492301565276850370),
(67311,126657,58192875947227937907017922),
(67511,121793,67865463384013661416065282),
(67571,106433,67865463532614861294799140),
(68063,128801,58192839049201556176898307),
(68347,114337,58192875947210895543896259),
(68415,129441,78291009732111948408424656),
(68799,129633,97635003581699521198426320),
(69053,97121,97639836493539389807528144),
(69101,94049,98238322370036448495929552),
(69109,89953,98238359551701098144745680),
(69239,122081,97936054017140490172369104),
(69341,95969,97639873819302728951400745),
(69435,113121,97936090919618248955136208)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept800 (p : Seeds 24908083200) : Valid (fields xs800) :=
  fields_sound (test:=test) (works p) xs800 (by decide +kernel)

def xs832 : List (ℕ × ℕ × ℕ) := [
(69467,112097,77536906838922991616002307),
(69527,119777,96884369689687644383086882),
(69575,116705,77536907275754569861302562),
(69589,88033,98528784806566340992698633),
(69609,77793,98839318007907642837567753),
(70271,130193,48519107770168624422979779),
(70587,113553,77541518952731161096489251),
(70619,112529,67865463532580772072524067),
(70631,118673,67865463532580769790822693),
(70879,128593,58192912403850424501799106),
(71087,125777,68468781875078367685249184),
(71095,121681,67864319397616628263946434),
(71099,113489,67864319397616628263946499),
(71161,81745,68771013334435042709309637),
(71231,129233,87962416433144169949038800),
(71357,96977,88264684358215751630850256),
(71517,95697,78442420323748226593589440),
(71541,89553,88566952278711707351926988),
(71579,111569,77536907275737523001887011),
(71637,88017,88864461367097310628038860),
(71651,102353,77536907275737527431072037),
(71919,126513,58190588118600736725665986),
(71933,97841,107608678491512512986745040),
(72059,113969,107608678491494366817290448),
(72179,106289,67864356295625967563573476),
(72185,81713,107909766252733321765742800),
(72407,120497,108207201828897929252833545),
(72541,95665,78140225762350313334245568),
(72551,118193,106555775233329939619383490),
(72557,93617,107909728931457081588320464),
(72591,123825,77535763289392164682205410),
(72629,89009,107613548729097576650115369)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept832 (p : Seeds 24908083200) : Valid (fields xs832) :=
  fields_sound (test:=test) (works p) xs832 (by decide +kernel)

def xs864 : List (ℕ × ℕ × ℕ) := [
(72665,79793,108211997279849436056651984),
(72799,128113,106404511931922216654751920),
(72923,112241,106404585723332289984227472),
(72935,118385,107909691889349592482318544),
(72991,127345,107006613235113447562676432),
(73039,124273,106555775233295300573923522),
(73323,109809,87209530880967031853287683),
(73337,81137,107909765829449378457454800),
(73359,123633,87209531029568225088768226),
(73395,105201,87209531029568227370469636),
(73495,119281,87209531322302203082443010),
(73619,103409,87209531322302209725958436),
(73637,84977,98838136276909750513322188),
(73641,76785,108509542977941974134319338),
(73673,75761,108507219120500720146843914),
(74607,126345,77992430736968108233984205),
(74703,124809,67865463532563727360592163),
(74999,122441,58192912696567362212726978),
(75003,114249,58192912696567362212727011),
(75167,127817,67864319393113578325543170),
(75183,125769,68468781875078917441063072),
(75389,97481,88264684641924936036255952),
(75423,127689,87962416009823397229365456),
(75551,127433,77536906541651329134496002),
(75607,120265,77536906838871314569234722),
(75691,109513,77536907275702892747426083),
(75693,93129,78140189305659100551579941),
(75737,79817,78442420616447567621916934),
(75903,130089,48516820085673655962568898),
(76219,113449,67864356146990137363269891),
(76263,118569,68166587606397392203942080),
(76471,121513,38843053809114704266791207)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept864 (p : Seeds 24908083200) : Valid (fields xs864) :=
  fields_sound (test:=test) (works p) xs864 (by decide +kernel)

def xs896 : List (ℕ × ℕ × ℕ) := [
(76525,93865,49118922843493481447557383),
(76637,95657,78140225762333270904015040),
(76659,105897,77535763140756338977933604),
(76701,95145,78140225766836868383901888),
(76715,109481,77535763289375124533676323),
(76755,104361,77535763289375128895752484),
(76863,129129,97035337545945997131647184),
(76895,128105,97337568572988998127454416),
(77159,118121,98235923865446749310552240),
(77177,81257,98238359268028739191572688),
(77259,108393,98535831030561932881955021),
(77269,87913,98535868068165818132728013),
(77359,125161,96882044237990251298687234),
(77493,88809,88416095233561214087203008),
(77497,80617,97791099794932260910008512),
(77515,108265,87209531029568781488359715),
(77539,102121,87209531029568781488359717),
(77611,109033,87209531322285162866542883),
(77625,80361,88113864215489130475424037),
(77645,91625,87812813352223780631873798),
(77731,101353,87209531322285167295727909),
(78075,114201,117280085336641782741993712),
(78143,129305,116378150948010452628015344),
(78287,124697,68164263028413724219541696),
(78325,89881,117582353401307356458125520),
(78519,121497,117278867423708539189201104),
(78557,95897,116982687365482366416193865),
(78679,120217,77838031056837757325936832),
(78713,81305,116982686649534821913069776),
(78749,95129,78140262516227419913193664),
(78821,85913,117587187173263838011459977),
(78959,126041,116075956102832977696278736)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept896 (p : Seeds 24908083200) : Valid (fields xs896) :=
  fields_sound (test:=test) (works p) xs896 (by decide +kernel)

def xs928 : List (ℕ × ℕ × ℕ) := [
(79031,121433,117278867423708537108826320),
(79069,95833,116680455910632580898359594),
(79085,93785,117581135772100891577419984),
(79191,120153,116224820606953309177252034),
(79211,109913,117581135488355970963736784),
(79221,89433,117284918392596837413685456),
(79333,85849,117883441162546850961557802),
(79475,105689,87207206302966323720358116),
(79527,117465,87207206595682709460617474),
(79559,116441,116227218976469652480592130),
(79571,104153,116227218976469652480592164),
(79655,117209,87207206744301497163843842),
(79691,107993,87207206744301497230952707),
(79751,115673,87207206744301501593028866),
(80031,127545,116075918349227661671286992),
(80087,120377,106706817466466319537014989),
(80091,112185,116075992568479701748181200),
(80175,125241,116680418156990439420856528),
(80183,121145,117278867139999350690154704),
(80189,96569,116680418157027275207870672),
(80221,95545,116982686649462797592955088),
(80443,112825,116980288144908291034056912),
(80463,124089,106858043437573564331067584),
(80471,119993,106858043437573564398176448),
(80557,92857,116831681453896755272091808),
(80667,111033,116227219701479373364398371),
(80679,117177,116529450868152643500509477),
(80781,91065,108507107863645340281342157),
(80835,100281,116227219701479386449840550),
(80957,96377,107157950309989960656750784),
(81069,92793,116831718347420089211029696),
(81077,88697,98087538683983987090262208)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept928 (p : Seeds 24908083200) : Valid (fields xs928) :=
  fields_sound (test:=test) (works p) xs928 (by decide +kernel)

def xs960 : List (ℕ × ℕ × ℕ) := [
(81181,94585,116831718784269252998858944),
(81235,103801,116227256162692327582337316),
(81315,101241,116227256162692331944413509),
(81349,83833,118185709087600288554027275),
(81423,123129,96880974921326719143643394),
(81509,85241,98389770436107627604084928),
(81547,107257,96880974921326728002013475),
(81557,86777,119079343143855533403932905),
(82399,128773,67712982169619364490791056),
(82811,114053,78593277796759380316915920),
(82863,125829,77541518952714664059996450),
(82903,120709,67865463532546684930099492),
(83195,114245,58192912696567911968540899),
(83431,118597,67864319690316521397160194),
(83615,127685,87962416009823397296474320),
(83701,89797,88566952706553676247091406),
(83771,113093,88264684074470829003901104),
(83819,110021,77536906838871864392157475),
(83917,92101,78140189305659652454877478),
(84095,130085,48516820085674203570899138),
(84191,128549,58190588114080644423878850),
(84221,97829,58792689556868061826500804),
(84383,127781,68166587309160362124380352),
(84407,121637,68166587313663961818859712),
(84431,124709,67864356295591878273927362),
(84443,112421,67864356295591880488519907),
(84663,121509,38843053809080071796951335),
(84711,118437,48516821549273724390344999),
(84815,124325,78140225762316223977490624),
(84823,120229,77535763140739294332848418),
(84909,93093,78140225766803333346609344),
(85167,125541,96733141840616171234674832)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept960 (p : Seeds 24908083200) : Valid (fields xs960) :=
  fields_sound (test:=test) (works p) xs960 (by decide +kernel)

def xs992 : List (ℕ × ℕ × ℕ) := [
(85227,110181,98238322370018298367051984),
(85279,127333,97635002874651961619646672),
(85307,112997,96884368527726494191585507),
(85365,89445,98238359268010597316823248),
(85563,112869,96882044237973211083049251),
(85583,124133,87209530880932944711125250),
(85613,93413,98238321946715665374644400),
(85715,104165,87209531029534146871822628),
(85799,117221,87209531322268120436312354),
(85805,92645,87812813352206740348864805),
(85899,107493,87209531322268124865497379),
(85923,101349,87209531322268124865497381),
(86263,122389,48516857280903528238418114),
(86383,126229,48516857717752694173731010),
(86431,127765,68464133002821324424743104),
(86461,97045,68464133151423621802608768),
(86509,93973,49115417669386050610006279),
(86711,121493,38839548639475688683211047),
(86815,127381,77838030759583135127177408),
(86893,93589,78140262223476399623506112),
(86899,105877,77535799746014655706171652),
(86983,116629,77535799894633445623990530),
(86987,108437,77535799894633445623990531),
(87103,129109,38843088653535944565983427),
(87165,97365,48970940502255952912287908),
(87411,105813,38843090707072927349459238),
(87499,108373,67863213624262444222122275),
(87599,125141,87207206298445679381055714),
(87639,120021,87509437757835344183167168),
(87643,111829,87207206302931686889490659),
(87723,109269,87207206595665667030386979),
(87755,108245,87207206595665669244979491)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept992 (p : Seeds 24908083200) : Valid (fields xs992) :=
  fields_sound (test:=test) (works p) xs992 (by decide +kernel)

def xs1024 : List (ℕ × ℕ × ℕ) := [
(87779,102101,87207206595665669244979493),
(87861,88533,88416132131553510889752768),
(87879,116181,87207206744284454800722178),
(87943,115669,87207206744284459162798338),
(88407,120117,106555775233227130919848130),
(88427,109877,107909728931438933539555536),
(88491,109365,106555775958253905037625701),
(88637,96437,107608677784464949113260240),
(88693,89269,107909765829431230341843152),
(88719,123573,107160275041043780243687616),
(88733,94901,107160275041027289918326976),
(88755,105141,106555812419466850666154276),
(88883,104885,106555813144493626931415429),
(88979,103349,106555813144493626931415495),
(89135,125045,96880974038621739787356386),
(89239,119413,96880974335859317408401634),
(89261,92789,97484256365797944166320320),
(89267,105077,96880974335859319622994212),
(89287,116341,96880974335859319690103042),
(89485,90997,97484256658514332188281024),
(89923,99829,96880974921309689933596966),
(90303,129549,126650404276434501658740976),
(90351,126477,48514533135265430991145154),
(90575,124685,67860887875378046689740994),
(90589,96013,68464169905300178625742976),
(90611,106253,58188301168175471605713124),
(90855,118413,127553556433902562103003344),
(90859,110221,127252542473114973189441744),
(90987,109965,127252542333503386888440016),
(91023,123789,77836887219076552092944576),
(91035,111501,77535836644041584910403811),
(91259,113741,126952672485197119495866608)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept1024 (p : Seeds 24908083200) : Valid (fields xs1024) :=
  fields_sound (test:=test) (works p) xs1024 (by decide +kernel)

def xs1056 : List (ℕ × ℕ × ℕ) := [
(91325,96845,126351825141786277433575632),
(91351,120397,58188301609510640687384770),
(91355,112205,58188301609510640687384771),
(91379,106061,58188301609510642901977316),
(91447,121165,126049593259040651244734672),
(91501,93517,127252542333521526749923536),
(91703,121037,126049592975331466906437840),
(91727,124109,87207243196455018613573858),
(91757,93389,127252542049812340264143056),
(91933,94669,87811706115251938189248704),
(91987,103885,87207243493675006330276132),
(92067,101325,87207243493675008544868645),
(92379,112173,125748579428787072110454928),
(92463,125229,126049593259022507222501584),
(92477,96557,126351824713944308605520080),
(92503,120109,125745037514330927909062864),
(92703,127149,125747324626939112505493712),
(92871,116397,125898625389236861038627074),
(92967,117165,77535837814942308016457986),
(92979,104877,77535837814942308016458020),
(93299,105581,96878649753372054292924676),
(93341,94829,97483112667682966293055680),
(93351,117357,96878650046106032219490562),
(93467,110957,96878650194707227669563683),
(93635,100205,96878650194707234313341254),
(93831,115437,96878650487441210092423458),
(93843,103149,96878650487441210092423460),
(94303,128029,125747325478101847812098256),
(94557,95517,126351861751512457648015568),
(94631,117533,125747436023389025840941260),
(94675,104221,127554810681877593173788880),
(94691,102173,116227182515170945079052677)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept1056 (p : Seeds 24908083200) : Valid (fields xs1056) :=
  fields_sound (test:=test) (works p) xs1056 (by decide +kernel)

def xs1088 : List (ℕ × ℕ × ℕ) := [
(94767,125085,125747361376294475434838224),
(94835,105629,116227218539552308100204772),
(94871,119453,125898625389219814179211522),
(94991,123293,77535838684101851525024035),
(95027,104861,77535838684101855953684805),
(95335,117853,116529486599748916738656448),
(95375,123485,116227255581694427460667618),
(95787,108765,125898663300503896002267459),
(95843,101597,125898663300503898216860005),
(96019,102877,125898663300503904793266564),
(96359,117821,116224931143322356783122690),
(96427,109117,116224931291941144486349091),
(96539,110909,125898699324867673279039779),
(96583,116029,125898699324867677708224770),
(96595,103741,125898699324867677708224804),
(96647,115517,125898699324867679922817314),
(96843,107709,125898699761716843710646563),
(96931,101053,125898699761716848072722725),
(97307,110717,125898700630876387286845731),
(97379,101501,106552418664466434286553413),
(97547,106877,106552418664466440863222051),
(97571,100733,106552418664466440863222085),
(97799,114941,106552418664466445225298210),
(98751,129795,68619602886946390743197872),
(98799,126723,58192839486000146791926051),
(98811,114435,58192839486000149073627427),
(99063,122499,145392407949099430963055081),
(99191,122243,145392407949099426735196585),
(99231,127875,145692240322933942654601545),
(99551,128579,145692240894873513814395274),
(99679,128323,145692240894873511734020490),
(99903,129219,145391190603601594222643562)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept1088 (p : Seeds 24908083200) : Valid (fields xs1088) :=
  fields_sound (test:=test) (works p) xs1088 (by decide +kernel)

def xs1120 : List (ℕ × ℕ × ℕ) := [
(100083,106179,146597754096024192896469322),
(100239,123843,145393661183711195872102698),
(100299,108483,146897586902241110977415466),
(100823,120611,146897550855429695584340267),
(100959,128163,145391189743449243324516651),
(101039,125603,145694638687893903262615915),
(101227,109987,146595355591452643907078443),
(101299,105379,38843053809080634841106759),
(101499,113763,146295486031376759108667723),
(101583,124515,146897551715582042320931147),
(101679,125283,145392406661086958692337963),
(101747,105827,146597753956412604515092811),
(101787,111459,145996944222419874604124555),
(101799,117603,147197420699232357108156715),
(101859,102243,146900022304786817041566027),
(101943,121059,145392406377395914148415755),
(102227,103907,87209531322251082368157988),
(102623,128531,145391189743449249632749868),
(102775,122131,146294268113939919955036460),
(103035,113811,146295486031376763336526188),
(103215,125331,145392406661086962920196396),
(103247,124307,145392443698655111895320876),
(103547,113747,146295486031376759108667724),
(103599,125523,145392407088911335401457964),
(103859,105299,38843090707072377592351047),
(103891,104275,146897623939826852205693228),
(104043,109779,146595355451841053378218284),
(104051,105683,146597753528588225658489132),
(104087,119507,87207206595648624533047586),
(104263,116179,87207206744267412370491650),
(104511,129075,145391190603601587914410316),
(104567,121907,146294268113939913713912108)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept1120 (p : Seeds 24908083200) : Valid (fields xs1120) :=
  fields_sound (test:=test) (works p) xs1120 (by decide +kernel)

def xs1152 : List (ℕ × ℕ × ℕ) := [
(104903,116531,146897549720557765470456076),
(104907,108339,146897586902241108964149548),
(105007,125107,145694637832245141388658956),
(105015,121011,146294267406874767921776908),
(105163,108211,146897586618514328144840972),
(105239,119219,148400443267921458086021353),
(105355,107443,147199818073417985438517516),
(105531,112755,145994508108410967782066476),
(105803,107891,96880974772673855371217187),
(106011,110835,96880974921292636497774883),
(106023,116979,96880974921292638712367394),
(106027,108787,96880974921292638712367395),
(106687,129547,145993217678498951048202541),
(106967,120587,146897550855429695584340237),
(107127,121995,146294268113939917874661677),
(107215,124555,146897551715582042253822253),
(107323,113035,145994508531714154691037485),
(107367,118155,145392443698708990112827661),
(107467,108427,146897586902241110977415437),
(107755,110155,146595355875179420498528557),
(107879,118091,146595318553884488556349709),
(108123,111819,145996906324716954033064205),
(108199,117451,87509474655827641052563648),
(108859,112939,145994508531714150530287917),
(108879,124203,145392443698655107734571309),
(108951,119595,147197421127056729589156141),
(109163,109739,146595355451841051297843501),
(109211,111275,145996943506400295445858605),
(109339,111019,77535837814907673332812067),
(109671,117867,146595318274661311726487853),
(110103,119019,96878650487424161018415394),
(110343,115179,96878650487424172024269090)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept1152 (p : Seeds 24908083200) : Valid (fields xs1152) :=
  fields_sound (test:=test) (works p) xs1152 (by decide +kernel)

def xs1184 : List (ℕ × ℕ × ℕ) := [
(110939,111899,145996906896656521099479373),
(111015,117531,147197420699232352947407117),
(111135,127131,145391188892286497548929261),
(111195,111771,145996906324716949872314637),
(111207,117915,146595318270157707871258893),
(111671,120923,146294267411378369763739917),
(111887,123227,116227256162606563326298434),
(112007,115547,116227256162606570037184834),
(112919,119099,145543743461259826698496192),
(113287,115387,106552418227617820254538018),
(113799,115323,106552418664449398365882690),
(114815,130055,145993217678498955276060974),
(115407,124551,58188338066167763979077826),
(115623,117639,147197420699232357041047790),
(115895,121415,145392407088947069529360686),
(116047,124231,145392443698655107667462414),
(116311,120007,87509511112501804626741440),
(116327,117959,136923911713240676486875344),
(117023,127271,135418731467582922427484368),
(117047,121127,145392406661105098553821454),
(117279,127143,135418731183856145903143120),
(117399,119463,135570031802038697636268226),
(117519,123303,77533513092826409525971202),
(117847,119911,96878686646860751400732930),
(119183,123671,145393661183711189765196044),
(119191,119575,147197421127056727508781326),
(119839,127063,135418731044262149708073168),
(120911,123959,106551273795398499995093250),
(123439,125071,135418768077326694827968688),
(123935,127055,135418731044262147627698384),
(123951,125007,135720999536733953895958736),
(127007,127007,135418730765038968583243984)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem accept1184 (p : Seeds 24908083200) : Valid (fields xs1184) :=
  fields_sound (test:=test) (works p) xs1184 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem chosen (p : Seeds 24908083200) : Valid allSelected := by
  rw [show allSelected = (((((((((((((((((((((((((((((((((((((fields xs1184 ||| fields xs1152) ||| fields xs1120) ||| fields xs1088) ||| fields xs1056) ||| fields xs1024) ||| fields xs992) ||| fields xs960) ||| fields xs928) ||| fields xs896) ||| fields xs864) ||| fields xs832) ||| fields xs800) ||| fields xs768) ||| fields xs736) ||| fields xs704) ||| fields xs672) ||| fields xs640) ||| fields xs608) ||| fields xs576) ||| fields xs544) ||| fields xs512) ||| fields xs480) ||| fields xs448) ||| fields xs416) ||| fields xs384) ||| fields xs352) ||| fields xs320) ||| fields xs288) ||| fields xs256) ||| fields xs224) ||| fields xs192) ||| fields xs160) ||| fields xs128) ||| fields xs96) ||| fields xs64) ||| fields xs32) ||| fields xs0) from by decide +kernel]
  exact (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (joinBits (accept1184 p) (accept1152 p)) (accept1120 p)) (accept1088 p)) (accept1056 p)) (accept1024 p)) (accept992 p)) (accept960 p)) (accept928 p)) (accept896 p)) (accept864 p)) (accept832 p)) (accept800 p)) (accept768 p)) (accept736 p)) (accept704 p)) (accept672 p)) (accept640 p)) (accept608 p)) (accept576 p)) (accept544 p)) (accept512 p)) (accept480 p)) (accept448 p)) (accept416 p)) (accept384 p)) (accept352 p)) (accept320 p)) (accept288 p)) (accept256 p)) (accept224 p)) (accept192 p)) (accept160 p)) (accept128 p)) (accept96 p)) (accept64 p)) (accept32 p)) (accept0 p))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q0 (v : Valid allSelected) : AllMasks Hit 13 11 0 :=
  chunk (z:=249561396390373184451602276761565828510540822466087499962383020164690034061389027956235727340022747697164011045147681816927903702450191177664063519665975118726174398465317463230633717636631905677026455148690215435373633943814625810581031821069076624154762656216127994678299012185006810529909823008375693675127029490994505853686555266937393776655481469187318245703144968159523122153796888952865198069739961520572765736520177920740294966767732269598004559457243724502613578376170421231160158141612803580725938691592290711287106133242026359873444133533299786661312474314689914980709091169691432641366815010400526028722994395780997544620994394247530713218399926425664634098579390495920981241036244734060225860125333545785872004429235452088079706684109219613232377011008272842067260307351273850) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q1 (v : Valid allSelected) : AllMasks Hit 12 10 8192 :=
  chunk (z:=14262358934772251294461723590394072136300043559445846590120041000643042373472001340257840914997218352533318308352798975873852141367526134405008793301606206857152672792978388856029640104612184920405594976900860954858540566788772570408205562298666775420172495051406263179594143393880440593695739887079431054675587086174255403100589208424284929259790133959312538101456928455946143712593451332154689919909671032137006977010262563452352855213194474111331773723398010829545967304438524520210423916005399463002305337198363656004484004225383788284871173463948985214084085240178045345222553690118302542551878476511739846923865491823437760281979919289780100659836520311241576741232173528431941845361) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q2 (v : Valid allSelected) : AllMasks Hit 11 9 12288 :=
  chunk (z:=633650971239264156574647645708838576545185729780837293969419116445074498010167404137303928398141647955545198009940787559764730327286082535712664833363509451583011847005268478943238486239347780730368921583586492383698437634725160714935282551848282805576361613727395395458859070829251609995149002222642732862094025643638680996221885398586694435143148792206258287347318346182223129705790263804455706506351316731306867151707070509187625458055232430807041446226199628930061700141933219964361391927145477870007257488701426956381082990099635552650177941402510531079322842317390158) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q3 (v : Valid allSelected) : AllMasks Hit 10 8 14336 :=
  chunk (z:=4732743955541296578254119767750677317209331194523130553271972588922323278984484841408235227645260501910009244764824406121142286365017023583305940964559590313352062091001411169010220026384484271508726489357782776350676530194299532855945412777411343999753719323908609876244843301543675844340654235457625793430871393609959005740078809719473502606271975083037377812042972891205250679930353174634015971793232158252789052047259024197304229674865563998057194883834955030528299) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q4 (v : Valid allSelected) : AllMasks Hit 10 7 15360 :=
  chunk (z:=629760315297716652189390899166536661124908788466202703946953705347613115025213977344881360133092037617824824350722789374732788021984318793012721095192681991014186808973166756526355657177633574579481929851656453550395169541215848907168727239291540713832821752667539335798808461539109268227233810070798310978235866161089080912240410593459935541613269212624951598851458812329802230073541880834797555092178006208991696519787804672108655791385601948363603958511190249184705221707033972221225068390522092844317874730410669160037420870512738000893756587824715516195746524922393330638488876365469057964631850602452600990203456858505362358813563157570663352996646957143046867181397391369882453336518814106614725196193989502160833442552295057993643230874779214513273731988991907311381477667352514823893086756589262012994746824649063060435443437432438209519204513327140060565843711797219731387596310471261126114610965183887169507955463117910995746181083015457463439752678475288888835172124121229110781502897642221280212867776223609447317432194804483133897935725416353382614754148938991723919791203025931310089061213647513752565818755043701948987681396080116330630234674429598090538719793355612975848821732427255809210067229742993580395628700704840944971909451378853081) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q5 (v : Valid allSelected) : AllMasks Hit 12 10 16384 :=
  chunk (z:=8221745044760920404142774379930317422350764526529492504863654813223585866738735783954247383925200024011384877534282401022315404225272969701202553607704249056732235597630525313116012496373376014915801635405125189638754775314442568187109802031331203090780057285440339667102208630130449057509248334052408493201161722539890281144694146612886592757337417920891445702891377210452256906260363526129830705164860600120607313103016095226346574256637604589039542630565214654444032429735500933073194594352196641880892168960732504543349825494843127873014592156186679538601580140939056891127645026918147045314073775019143398772221446548466300166052224373547564420622335435337031299919480190107904667575577462080904888700) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q6 (v : Valid allSelected) : AllMasks Hit 11 9 20480 :=
  chunk (z:=4484510414416244676474113516546499392655985067730563986320504226072693382958628703753409448989744153329750370130447920074203036858372270311991341605656838099437062860086616966400433847834891781082629893435603927602216135122396639694533196742419784090526906805017948821222509671751407585719499998579135001237089078001278668498607652736116711954632204685635864987600993413925992520249347667972252902848024132431698654596592684135176541651289296555715339071832458785834509706180109804353974389664268577172605180057575886792862176248627355587410305313149231487402318510373620078241375421989208) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q7 (v : Valid allSelected) : AllMasks Hit 10 8 22528 :=
  chunk (z:=127786488130901543229797146436146200691592282827934883499464215507221647403503529902534811683958369877462163151467983503992593209421259872283717576986256985783248205820189020410032162283099684615112195853918453674574091473266444772805218065586949397192663720699221118118104820051336020520961748232749844207424574453331638403341646289333054962365837969741766342590253919080263252054821557209000790713801832557862826655633865501195456925122178800878020988130201837533468546079990743348) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q8 (v : Valid allSelected) : AllMasks Hit 10 7 23552 :=
  chunk (z:=4823451031353288531566662229343641392123835282151010878487010426036454548485349004831072023688506166609498722890705498930946304676870935647327021519020995860164732779595675742047797299656901372796376036870556864721720933961832880706709506391776479464404830979994293536564295868144818390999204172734105162053513774141234501379756399081914741058459207594895333519766079704059155949425862580375214246473396726442456811062739958396060243269628836967750051446756347977200320008590947645567448774029649652194301257062273857068948897029970169970683108906790141914575843401490983771040380512362358300568340689760044188331053347022898811238822327059524747878725148586312337264096571059503616036039846275607229828104762366014701836372031429591083245687043459928869956637484861935179234318952533404747369543625970964696030869106536439568807999637485233560353332173930305355466316816777218594155078144578043354627470563095395095989640007064986326179843555846756627230511743966422091527048620481261132143589395739676480282848379179760480678060518084348661395321185567044428839953436386787717169606283196202375548190938317159457159913588544639091031366374086634095837291984549021818352455060690865219658104479620765994156626114790785954500961267259388204323899514269612605603201939059742993041173683035440382) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q9 (v : Valid allSelected) : AllMasks Hit 11 9 24576 :=
  chunk (z:=169457261254878693604688437513125552374836817983918676801796328564522096213537038018701899108081972398010728081623455904206462957489488678670172134495737904197098365373057462680052749225296101908837041923363319291771305965846089080541321894838033835773285756160632464917105494622025995882995443195053798966252550075380255758505950865977699052372181924441420569066083153208591249650121637224596004883600726935748989913139468864427610103983389784177083003416453280313957661319516877712133108852677753949391122213472205009047842024649851752474648610389195646609290315757652052658292832699875670) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q10 (v : Valid allSelected) : AllMasks Hit 10 8 26624 :=
  chunk (z:=599984665713869932173731460448180412441382283979093040279362347956305470405731520374785285016976475596693468496151929405757382656355186897601726049907902648727093318982776418317960820860908646769035561984861034556725608225127385906176692614740867329808209230249095295315159543322273552376471462230354782925437122566720321475460688379780850893994705812132837057428949272159852426508171450769043621922805661130607830948133688631547494453419092679957565538168248059908089113318308184372) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q11 (v : Valid allSelected) : AllMasks Hit 10 7 27648 :=
  chunk (z:=11718464401122575889307412253489326290792587389984153546514318238142188327880618665726771563838344632434736439645476672575937967765866600577001775107966661751652196188675254994881992987134970477004677179526963964230082660983031944734872622137282203174315592160391758925828201353705478552227446313167226502699180654407231696502760310089990619240449284993154715925086647221226390258955586729944182767615740033647302182802320126917977166687763109063930998871770523960806085086742540674087119163108561444096997455492930138859864886038340476711333323374959914330143789056879538653287212942141670341499963877304275794929961200119556893839415407334213056068686471155124051052920745338042349655460787669769076210314000682741959884652717804291009825247680846874452776478546764980417843046895719540727718794906303543034220707265131407013667339185500608487483928837690875281905612760237236385822173204531016168421045599323297030193387314847544129811312721619553360673926792010560085340641695432849523276500740990022166137214552360182482796213278495120126948869858185135024830865056716239652979834565840536544941406576846580105907998961680384421721255432029482653510418219976474592039644100285803795055551154935120695669734762474150777871121104534356754905734642686126324318549734790542937876480778103096574) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q12 (v : Valid allSelected) : AllMasks Hit 10 8 28672 :=
  chunk (z:=18058055909889994646952291650323789929424399573596937614966913900064113069225588193351655083522839851034070187029955881902974619607453689713983490458671952258069785737666384389119699068287249890835027728424572161485205620777608508468455606103973456522180658628076464179046852318474561363186990782170875410168497048646042444206907716266531705143632817214674063622392539132274397617754658363592089733538596642570711169383717680879858919686918397050042038962169803183954875307405869364) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q13 (v : Valid allSelected) : AllMasks Hit 10 7 29696 :=
  chunk (z:=5870848982007968586223602479533053520414175826826652249561422756316417482320413012676858544974667883088089793669617704423006575237010686216559878329091348385400826973935987147164398289283390615955959415747085801900434474103794816554302080213012401652016448243165986346683185451814438096406978682991286364518472409759404901091669222157248908285347009452267703494810285194672304123315111113920664055036366227412481836004040692985065501531505406260196607929215266456214403383344581551686073553340164454561518776197910896067963358088936145258081996444206465857996106927254879381169724445776536459555282145795742856161259658415576834840468695008745367422276791678513109011962451940682509828987715144115241106907347835584279375172445026656150839860711055018608864194175644263059199035173575227505892118573767800257270020051078628629814047002128786887493223843050088556537170016321554065879833940122364067539447456790813548716378995483404566028627513845928869815117203499509269357240794664905251331637987631809739250869070070174933519949089626254196039651438377209425066690523877727005950758762144110881589054956661796622073910659876005224554396443144098504656665315432729250338594795593359521032702498124666946346531762487544674619726504136091262467966082199645215373606598884507557475772380163867902) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q14 (v : Valid allSelected) : AllMasks Hit 10 7 30720 :=
  chunk (z:=806157745732350344021034291876046519124622474723545639909253288993448253227754439460744039680798834487996173490670386527786710998348335930651053891499447130545230749773260230488912336638126457346781453917324402034137100711262769734700179664744042702823645478995011109262445280600563645778424925568162681383510392092807062547841197856244240882763092863698351621270145406389566473517557435127281493080278754733447365621360922289862709043585867043189118118984670760226995486335886201714742093016028778730841359180485711764364186413102644193677224992519583549254234561064602554488376764552785307337447185797694153351799118841097889905920711382821174854329378370388074201538234215199074953639732910334445927302437637548171415160790619293683280047509184432734885903947722349051977288286635979403730507393140326662107132420512105487219024731871836385954458829470745640289010552357264488310205183025849053603840946148711353556438594669033473252712369370641363112427342290938882822411999775559616988453316987870060173921994512251758483463475652534392871561664840707749407253784652835304364974568921803791861539943400801231522555092664589606441070675947509703873862028197071899864935563954270524571707298396213727256650710803121849418104497716375372227412062809439605293166831193612311660585797691639038) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q15 (v : Valid allSelected) : AllMasks Hit 9 6 31744 :=
  chunk (z:=2382443265658302287282329745428405591141166863502222506756524510593800284692666458900184446969781620887451205056224708337491062429051853215525636139178187720810364260669939247053464842310028678434809070077705974500973131221681489204129453194080016136029543182878775250669617237522915825460638608906785941179044073200884373954777233411002773704651466729353695375645757737186129834771758821195161337730912812266248577593889489356144053839570978883914188978210348007966488517222308975008366698533788988381547475732831563625939403176979390616841199677087911409370922621429690229722287329840845727348601759347027241718076215726055759582906857404412134208859734648471773296445538121421949323998450472752589733099827965325384029302108356494147579483512867634662949541128823932353548553768471052902295277723922963316738782776049717030927764845042651475297559137962667238400734979957572146628930158183011284878302) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q16 (v : Valid allSelected) : AllMasks Hit 9 5 32256 :=
  chunk (z:=353141031409566737644708613513898344129097643262536086019996368921039997119256053425318767198864464101944861698229046201679831903931770078055997819328180679968274775832718592760615565739376008649052569194235585825389865854384409886799505102077497769021990041605515639680821795587021495284841083846704870096742578443387435848227400776849388303293592333356033874606338860260181327378049888505806991606220611493087877785796634005713210751906556993062465155498395625694036363214154773800337214678544389700194032251767975177667228910018266350018285963880798718040736843530392905144465548387369875317330860621614979968817820061621989011752095197228520446081708133040316349300284705968330606578423975986584568809810901263224175935429610779085369774416113925950274977430888399894035591328939630369445319571752468553458218446538883360619963052331294962210057386913818667661055766599322358617257502926938898333938703347124853977260470143741631942770911628919381275939464842916983879620442513251248934904677962221241333291729979310982249604608301460899105607321234357849086390563007184707699288270629083859792498598811524211137598572955513808955275015367303569403709136904907908068511916540073529234703703266872539174478948161320300682724711378880539054732441313047233854113340290040277719787739215574532069607390184487815566485857074055507515807824215288019484061992909) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q17 (v : Valid allSelected) : AllMasks Hit 12 10 32768 :=
  chunk (z:=85302116743398923586764794258201151019226208805324551007320645692254730923270576000344047545349629068163957591076114930526307778854448875682914322107695089799912660568747387143687501013235946666543586077503778588490461674404821578089066414767476782083349511967959371787940036592921791054816734536161441983743103612436384830020208961468800071123987683801772581930631798067342397790665031475991750664630190048080161084280696827279445826274431115952022235297048826096488617140522758282547858792097862067930642085629634513668472648241932842644754444307569454255293364987741195920822532429531846773546762683265982420158841298401926525801929037199702700219573752173893271620254490949985584058074252228114456503950114297460546666882) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q18 (v : Valid allSelected) : AllMasks Hit 11 9 36864 :=
  chunk (z:=8710590875827451355876684192902914617173100159157899474223194388720735488251698603750940916993835658816141922128035580586989262602860096189539434749923789062545943640914746335972615381134146033096396542072502761940591656138139804197617173654534885962340656897458923922090270187439479671313704073394673480775822542762214948880137459868867902400011256508469188293357922902514936466467958909876928022546393515600836165289282689198324447691815334649348265646794572083092544910721774292638529255495904178690931649075585218535168224627913480814657908962671574561392477047745998592674351748931249323423651135842) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q19 (v : Valid allSelected) : AllMasks Hit 10 8 38912 :=
  chunk (z:=3722701763358270398315768344840767139408623970365434253896017928025350026184132831196688253065513369252983359768471784346766436835545622786559789223184703623438346194578064973860747391152239480741784367060022827843252794843462448910890748611355784891128254913458444743853582494146471345983725041164397266602351287342725956531475164826862286756448871294807165906270463550560664908181669780371038482592024748253872214180367244004797611553980230132250584818869062054124321981077586662561460584762) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q20 (v : Valid allSelected) : AllMasks Hit 10 7 39936 :=
  chunk (z:=2642199488521060336936855382809498837601607122446553624375543620831043127132866282089308425329000918260089246982610745488175481429819364255020403362488720680828374385154618722658829170077039682239994100908652402112388558702553599162671677010714549898522496189262277954984332397178116352164634007937375439492012130232470593615798540312747110749020959859374590422348865592656240422710254193684097339218025619963202574717422934770662517385779948273338103695332948557203775745664146544095474390935238186148576093681321152216147114897346000476502769853866052387425481032988648963063515833107066432665232839575913367612686378579783999468051117168910893096216766356553297815973291623710428862924292644252957947823373441733517801295511506784661147813390586430648478704619632232075699292420700974551551302520495640885166871281608734232189138594018504095232361971488529218862024092261438914929712487109980875261434534449680167912825067655535562759577466898149641185984100481687699366811862832469937912562303117384144105989418152324469802454545067353276119653096973076707495588343236789819087329452853253841321964042112494575690888643327989472448678379971568605135906134948412321515929731112529360053890997268530308606781221876095113366730737451932429192977605985420568875703960165092226557270889703239977082605791673073642574506689816) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q21 (v : Valid allSelected) : AllMasks Hit 11 9 40960 :=
  chunk (z:=154280359988309331783188415587100051808066558380791715179799503619264093314645859726312052474978363314206377698054807099413742525809116433456648894308308361170621480808593524063709249313778974431726393657502524300258418308972287357656193657043011199983355813987687160558379365081782178971612110224932492713399939278069294281211563221521683514013709919723856190284066889050679481452788389327145048536554460545839654360085110476348899919018512519268322311545889111723575580290172493639388640354451970594043158129434296317352294149661380731310985657094129723001583425403267849532639614297036987992552565309788) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q22 (v : Valid allSelected) : AllMasks Hit 10 8 43008 :=
  chunk (z:=4179477647689192878463225088032824960493257575241646099944328220512032333558224931578220837166489568521093837012546259328114978121568230833632359347759371254066525951807029753458017489454680056233378695905581117762027853670952264072498119886050688063328972886629177929874980525329160256115033335888223988346353405500116978620876589823464355289770786221265867549360984833620265504931435553208684776503769994765177807363565225852333783433816268599231784309122110318335829487064893454877439961661757) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q23 (v : Valid allSelected) : AllMasks Hit 10 7 44032 :=
  chunk (z:=383215950509637556426250921369425061953604342977719076493614885728364157623190382411612227641480913408894336680537944385787793542154363841747278480792587016365512981829382059764490890247586921731462397731757486162792980014418366965706201053614729620982466054137006946107722895865548680197392401873529583151183771777931359061075464554680284564192185204409507447679033287746844406210059803253969406640424473648344530417057146402423535912705144648599262910622064490092357657386365114541063534682372732159551796634917586378287744079607666066098266300322943817047733772207294516282081656711999188957973272900786454965249685849857967258433412904147692162494062924475695869483835329302000039353463735210613864161019251549402720113122044173250918152308057365437872238908149639868275684628089039149450615234015356661216387626228362795734259491512289584936788294843455386509871092691922974564933083645969551331242347335575323481188984433587522523829723476394709138104852112593360339600574159840034186786726116569937560930563040677560285909132209643481570403022575293957510628468435991762633428082502541039908066172868628124392313510312313239552223649906141691440853183588811241089841978896397178597779866940401662146219263451986005148585475871697528345563888125403628793447202518505788213907455273166844026694493365488327216735195101529376) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q24 (v : Valid allSelected) : AllMasks Hit 10 8 45056 :=
  chunk (z:=19855085340621641570019698329421363354720547016586760775195929705845148863146482450641078454358825508388932335026771190423153071261518085861312139144006889517100595048695296640280314300195659316432485406654095053349942023131656930475276417803236070207564137357598424548423853165493824780217306129959205717934339027208797290993728098515888499133816065088505499348381065145371723887387112488853101421124948081970438320547108136253687417197482611996356939249245680181609704941681736208017115119933) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q25 (v : Valid allSelected) : AllMasks Hit 10 7 46080 :=
  chunk (z:=5854817741640797048169773157635903601005454764825382736690958142850034801976415461711863584896075111635605674550713437052641027353343534091057133677343442562346560654516908443390856806800360301042415519980983833487569804092799358908908440268122205836467321517386714858341830851512997954656621431018735623504722679257091006841772163144035177864961922483938488916042283720486015372493888211978397168520137723151540588337892294664026479212488241363413153561637357117026509357143351107353105181951636598307027566793966251238640939953153544617016725178050401154141466013801586721589194776643712695142452733025199464616008869681042150285592319734712659338529203562939660087519102487340939810095206792032150466597192841163491963477197265269356409481803613122569216889845220580150551385494130542607666434995462685517856496031012734875720532369434376178659637010501388156432552782483646229664682285009389081258695802366166662178981861359977709784913043690969237976522709120925904347432372992640433116217371847800306464484017083280659093352491225053462649039207534995631588384436528445523450513080178957433225979333846361557591140137475151523903217442518188710982019349932158453399364989007211581432513314068705091749526882110916457762178544262321401288744156657478155990425305407762030308688177011201396890395735667241385710313280778929438) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q26 (v : Valid allSelected) : AllMasks Hit 10 7 47104 :=
  chunk (z:=102356494308350261317075831757499659960647861904947199632481695577120583601927356221116691761030812063797748477614952523578928388940074696114475654199902467448948508924362143387956782223384329199013773083997316325534563384183701509559225315738790693185744522488130519994301855180242071471087069199621130179456092759589415700756742425304336068426827763763574574409474171671052744371631420569065298004839116270213980827444708584807978104690402498897399341059346637770477955610454808500467664967946309843830690143364513814250907217450555930491063886928803113729014344997460373906453681297825017634230468337288041942205530722789314860288778533611822518864645842341372618689270037202727976975824054361668826717110170854511468386051664996905963988404055725443833121900851543572795180213360856848036143673691641556362595573515901261691313171152126253577362681320350160532872654628888559343242115748173152208545811004652972080623617599711675561059735675015890404966372952376100081381825670291612997199514308645075754576649227208571369749344965001132418047248273880304712916479967985474230218750896734003147785910648300135246968363962093993483124586123310385883656441944421395228084203325376164898822186338073992190957392437282621320881083626440252041554125399104285638038538684353209936530439208262000134486149186882856984426401844561182) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q27 (v : Valid allSelected) : AllMasks Hit 9 6 48128 :=
  chunk (z:=1440100653155768243587807880297372113345037488646115357215421091405091405704542489239432571981651215598423750434036516796440443915531851410407974498673768124835532570371833961774357275070286226215336445098353620005880539235877828082260600399528719310936094152658002648659750666489466198198958400978419279236366461811548581924544368622327820791115208715080815558431140448565018424054235571390605249883811588434948448376924708666193354990968606810662489755643687697870263136030327399615483812879925400268048068207305519285463987470370389334525686497919534022098855006676897773160086860091684696559465028852975359290163798004427650415104747758452108914809272164467703189941155832692393141741085714920583628515223872543771769613992047145709522935761139908140035584261199051625692653424895335951878358789866291910680738414967522196654076859763257054448443700016723843795856263067421051098970050496914132139066573081491970461742990328) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q28 (v : Valid allSelected) : AllMasks Hit 9 5 48640 :=
  chunk (z:=689884548759380583326654195890798877412785825218407181257530600042826748160159564955156134088585254877900097385311512635717627050532138580058167649866415748828277625583390825544326543703538120503542978923106829110773396910584595346971936417730411508657033726312979180648471080457660748714909177900733601803495747743213030293010135145485450271700332130042024876755336150807662807178484565477127530659305633566489573962493310176499491372615080774667903181237741712881593578582510524420561531296804533895171620607606427286884072944101184159100747775497595197012875544550679780052171274093838574854873803007923392113229870980908912851217736557319750336605370163376279379161723774728492100309535051528614781228214376086608550997800795346430971797772776144141263750164793529323786042441648869303811898474344527533176886022588927984576915853685322820425003391627664985093706633718365964367001980803051539828136810831018294079876864183189861652515451951636884965352498848700307603388434102454954016628029847029087655601457676513762873620593222941450297904701013377540957039259773860373608862940838166262280590004428519240549381485698855925924951911238568380586115687399382856147540913321991730739490566720384123873421204143334004955991902631115282846634367343838363088875205947546768947152562053522909144666012973068228969866244825327787643874499520871413133980743071968742585972712570124930166925101060) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q29 (v : Valid allSelected) : AllMasks Hit 11 9 49152 :=
  chunk (z:=2909610326893085542836852981998211662678120027041960639232949515211836179658771293462805104120097140702366439067570332397825504293288751027167312469851154442645686977196716838664063752364739225833274287117130828610664482885025422793257750276521091957643714825999845529567034347143216886687845906727380119529343896739425511252395367124993707039636812178914175493933976568082562455562607512561264891171642890800830641145880385454422674509115511069905840868223265620170383814118547052240029297479875551829156784803383601219060536533994563368943384852337022101744629786415884780323096018283939412444098141159777) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q30 (v : Valid allSelected) : AllMasks Hit 10 8 51200 :=
  chunk (z:=2395286884083134755914685960768766138277524968924416499583873605318578854445264311566752654636323058281023220947098442392150647094317286307014271529007257470953967491364731911764430531762700547515359896634197850967691854735198569552106835608913631624446529892578882835768992006567427764489107735535632996496355624916794232621275266066074074518699099470968635866791984764453593995239479764005949740932999995562441492189296853833310168640882745072273645939396814720071191164900987688431683498213692) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q31 (v : Valid allSelected) : AllMasks Hit 10 7 52224 :=
  chunk (z:=14489364034369909531482788727863701619993838195915663921442788468166550923854641992110238545248073067434515092929970334204145655973699688705363404344860621483344592663656296777711278017109776534245001796842940350845211433324026874936669250558562972537900073310592944078646300392280630590219656703358294106470856902519483102938327350074094242891201136209771755223586583371149280543409010305788600871641506843561263439537887800501584814925322507093711548091636441885872305051907290548113175191879095516137664703982600328862701521832007421221808625221868230264330013328314664405272570859253252815391257112079556046262575874800042897594050636926320386051309355326605018095344835098116756690531484681956112889836885817055366130366509763880079865138251349686430814380688934820898807563144059533109161329326141820205299906345456195416889715076331414726832990069103149791706690616932844200641496235917841965723152905961315741855230997007805683662209245617480274348910275914372643615589030919708158066278911452722819296741849961816196128894018750242259287530460407322016853669553174949868897565407086194081767617992082589201324482731344398839393513359291825303013455057466224325373394678967346437401865012378483019811740839314709490809657811295784315016522359088529656039202822637851583951969666618916892430659757518464553170503331214787875) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q32 (v : Valid allSelected) : AllMasks Hit 10 8 53248 :=
  chunk (z:=5157216992223323115261120207789136832416348793628082558154243040329299283009916530789379316939668351373627226361434103737294887859490108954017275878857916196896376788337274962178460348886711811491679631263368021706495223509236137115360298950731065962655161435226265781321049440161669077380416068697107507899762377199691798961964123489493046036866264822593803178895197738144785088180850849267209180038216336457131461101669846675255105792938809701527652328827719316789487570551807912670491980398909) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q33 (v : Valid allSelected) : AllMasks Hit 10 7 54272 :=
  chunk (z:=30102826327985621855352247465090382190751191971706342847149125246864714473114801634936410874308452715686605268698905978157881607126244390636209084796570084599506915193328185633256691216585689550808562898999258670459209207048048689622127704206215422910679162688376798969911784872410839602476756189819052279426373521362078373260233830344020160128384819593361133339418226715105531558658721782273833462534350248280671969066203366344328188592627928021291252326570704480980022255792835181815471415183613400083925582985296806911843892665160135003003861399221507256789330660907128740755199495197423390352384492863208916162239487707944732210692030611583676825657864292049846525002333968123953199058559100867173531017613746744225857215371482423101264473187876016700421382900008701552865766189332389495611051086146727672470576262516692363761147855260672115802656726147090389270037662894407877792535232526669502747763698979819804603518147206460701549526803335252273926138896624696421104510672955713380594999152694288845971001437906951964009146717985312942749109684041271970790229084328808190673878230193322467579633445469776659293270350945056702115843961673729704700036972241194351632535750663613150402742116888996836142819656424002088849640549855523298436584783197074204395037499530440051810572398563091755462803563036853508955324311890560290) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q34 (v : Valid allSelected) : AllMasks Hit 10 7 55296 :=
  chunk (z:=400719219344634623788815697313309955882343469903476960136199599206583034207110350729617162309939090758458054622248804459132571332793613862284016311718516923634736879293224465209848916382825452710797063560235392391743310230097122347370886306964490271663142471221409291294287720200081738680155484541946801931884231640258382917076969503967432151826958072478542206535504987791800082239405605910819717726059423698415850962511334166014411612406604747717615150850437555885399269302587310968286220943239615269835885869413618667019164969193083452152070487290387947277427920034252805790247232257250879536944602057969368227807030929085183635062596964142681665774059207024015003543539349813991288391596723458799653032412904499826487770203081475067228174798572001091398306349199945386606644245473842698139883696388112580947156657145198431565529882374465663898234069825380511628589593892619429248984896565086548601773696080168892809420487978058962299805747319560961688180697081144854072837800065385627182139945506848196570381845145477786067854474346058069366929620861816731630000627905374167942164211073182370916023474624681855773871256888392604298857431211309839845723782417279985384995032787004535525940316820464202089337659150230679400563004528810760093385295199856992494502701131775250200099829118436047604122584203545878232352248364008738) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q35 (v : Valid allSelected) : AllMasks Hit 9 6 56320 :=
  chunk (z:=20586427401490252195432761425701881699229856589045363424193226496878523908856108550317571741950862681417510137830534745689629594817467180904278125594044302025942666183445587433236999836155046933694773392771636286777005488477062332436405335933010885309774566495354484748274531026018482220321133714213506473898786967549935810340961207962900617486605055567397017151845229035669731193185327986125211089807743893030137647809600835826281944039315102504856211109885896865875373941220364547836146149302410163528802335764708985720610308650623174178088982757271951894868224921417362746736640105436858320842213558881026847017498375601683662982376092050093769071928458549534431395144575465930822149735084010642365353232942362238332986727370713151159393856260150637198108777246887131543829764763185249889548766765683434880442880588209521725538448149585238312178604232275352686861583957971133746408480838250360208426557883141482841999653602297) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q36 (v : Valid allSelected) : AllMasks Hit 9 5 56832 :=
  chunk (z:=13137818624111876202203203135296441636461935947433478645155520223301394627082624320485924373577215195688227030906257511097063852532567493970176903112499355944797685623567011462669350197952186657468778667093737274631228529780554609579573688455792987383172737078672703237590863366482614299620992630363066327893054607250296448317029585779012144461441167775454128612225705327536858544618787958901445668043121055390522991367719465194431824521917305381269535828294115661459639601637055831376966071546242420518344970847935152161341574598603013138245498527524195796006594827706577818228981978320499163074087364674223705707059881200463976565342315285823703829822324311942717229566521121450706366739134743089620529837113267102633829569335737696024618018242937080764978439808478089880480451203382143387961182439094254855285692681724281005332467201995786012216257155008072818453972605481722676839178747869846518245874750008212120727068392860381092158389560165454960969704948612599198684331935386708819968349535165825958268066821625865647454942360258984457900921114004441190874330768216320713827176509607438737195206433332625099111542340243908786386154553545735276417736939169031655234835642674213777434970393171245981495310244096373390159557855476441462441719892669779380472442702960579338684819813466344027857127555073699956724528418757053790190019494549145304854255996575420675562595800575265834351099119620) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q37 (v : Valid allSelected) : AllMasks Hit 10 8 57344 :=
  chunk (z:=9581160039824497810223218116668067392993962734039083714279645359700523540603254937375987392657327357278020348559742915168145742437039804571884895909582238343399136447959333196930674026635610445470969581660636307759547463726521838036245472273026658207188155779269953001872641157365430954675734146094430113215250342756388363261177850963723405529773693485447891595696638277236830215548190399434397132717296394584550824706929963912671127867697534071033618801020906631285057820076475879036494076510525) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q38 (v : Valid allSelected) : AllMasks Hit 10 7 58368 :=
  chunk (z:=32337968523879128090928489730385527255408260476257557546302251656798168652925426540637112543517912656968821031038294721670869547673150257745341162845144076006526884965840201349152577680679360217005077170982887199293251306092562173512895538459646519309432266717500518220672404048753917271999803807729688412169130030247458778013944500529213001054859379402464311531867986023137400641536214740344363376338432700886936521282664270938104650092212901350809059974768460892852030012671103633860024333228532048808309230913728937996040626645440413074781020974191449205921808576041078950825501737127759496587584428810570804281838275455151200166042058170036240852370291652429049768029167143576159670396356905201640967875178250470690625726855089290557984093438694570313033873341516698924075510371616332477335907358535696365794020704195899844530759499891625882025307008802880519781525559616975214378111426979664157543732281985296594819084047779450958576984057343126016625766343869922663590782297253011448146795302666669348917796834014910210766756764791906759223903737915886041312357482803118845068104562269549346924615973888694686137299535068635667780195813868261970491029685250570580360792227283829840854734264246328006440832399533903316524012818700605249909936910501290832114835016524600953699583032120218864811449039919425164623526045972628770) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q39 (v : Valid allSelected) : AllMasks Hit 10 7 59392 :=
  chunk (z:=16432610430241347183839826362423856391181866813518387894886472689549327568909592925160444028798419138484675746524963785680531174862733778096823826023238570710661014026891739589427609178387874331658913231527913990337294461396426200952934071953108097312127232971553168253449412605250724927667395013008089103055267924669231513954128479037655271862116112499431650670526385912742687142519508307357174427505147550641062934692288584934143257671845658201612825797260369698555499912950909341621190597885268291092171753090457752374911085750729296302280948115772956417070102325232818372546042282937492677834024122709721562701536297902214604376670404625706176745372184462992623537989184696915981733841245277721593415901412544849067083548086860756129103573709933195761583009783559442036300412671772276536243415784199704366956688152539066825540651527943597311625236180036076685208743061951507980438779936447562065864287954577732332268412075690105825006708080916581203851847691304632396702821746823815060055609948235267769441804689655688157715110520269508244117977958506218838451182460051124479748569815234457480756717031940020529914706134341661678173046676237202181347934518989685213813768242446963807211588569453275843825612325815494714867447450886221624996649117806561745081029598896250880621375847239316389677303391440979487668995824373138721) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q40 (v : Valid allSelected) : AllMasks Hit 9 6 60416 :=
  chunk (z:=5506805258808594599208685184908499964844204740148133706900006325198554786018842015945223658684373387539079953286149362884086673237859868184929988690145473166723980560426088026852133812036537362122967696838817936200978920351599371508069187810810076322476794184682221540037876746601243137089482761067499635633990018920573684887963960303716411909890371981493910446906332200919399919578386498652265321411224334627536873847806252470935383205876617724399683364345917626085455494194997208629898168624353935364490550507969307920205647610311119882432230743497737826360796293165029921964377718298798127270380236018934370452574803887380102381767150295860746200999797625022042443313955811048017163162528272262786323263567746739337504964425262153006984576434362677574758153651250604191400942714440829648456060321701064551455111623160312392514974259526673285760385357991815499347960420569399293648133062772942772569159691787438662558499931131) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q41 (v : Valid allSelected) : AllMasks Hit 9 5 60928 :=
  chunk (z:=3405599519900504086225413649744702679450336199515237582676343008849362710561383144856537764659084187409352650594097515558111680546684156535838329223779943837918372584598967830762703080191645380753906431470411682181474832538708897238291721163960142110976929891523834994538967192086723212858889758546605840630269101588591112190941781290072194804140967052388415296036115725430904099524989497615833875258434981850871948307710319573697335824167520587442430407216120834964621915457496490641040311937456985145900742594192504405698907314011166755260316736112857905497831506573249036755297974815604757122749348984215751519015855952718109308121014490434665637533221471256973037941759465788608123576627023753149364177560015669016474799147064271461023617780614204369532467576548247909177472017881677419531095214396014078423970947852258767635730486816554955842189307131381232856189443406337527326164128979304107732963112160589638674595686329947387495498225554402587191040037289074389790440365688388238912113371720566037568490804063177378172214032706897609259457138316022524098182179683602989428850866291668237076670729875037686913497805287266420881481605377448106613932598271816605382691674243238999275329284800120890002912221490451404479272094648485089491791957734984050248077906573124144013391954890623119083108069443908968205830771226508028730118893354768372560979624269039389434900058131744217731045984259) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q42 (v : Valid allSelected) : AllMasks Hit 10 7 61440 :=
  chunk (z:=2124877067409898606138549864965446364997440222074387838655147891318239251824950644694409466211649242588571939656119063286974647126012783030855252318982398673604547307562240120483678708453801485394161432115832055465875070424100569714396383330658594805149205775951253757411756137297183379154747330773019307749317908535025871153307055891713731012507798770454827227077155710614195664483269607158804595497895923631492257197783002216260643283785675675830419097929445272419913853513353163275984663644061221236922464520238430820271478365681311956544519541934335180187307029772249842676642189009159800691299959955109718926849655096115868699742904952446841146479123493143404218313379303896700930827182120745622070586488186849131754119529052962573558009983367271281729760608847844378050201173332084987964395380194251302634811739210813916146238327093485984238213008682506032978347325414826507730486923209241667199988343518575707758315914012709759371238672781493072721018930238714035478035650403386855896393290051909494177873206178234163281516849415007399466358856291201951616474161205483933346421945334173217929618468052673246848534281932286653181321933044152812496442067085736998158870341536826207038410986183974222457229360799396606535363152212447835721455772901254937881908186451743396826927088998837415649647380878588666857304608826983713) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q43 (v : Valid allSelected) : AllMasks Hit 9 6 62464 :=
  chunk (z:=179936089158977737653701624915845359471503328384189948060478602945183757063752365929331736112761872823390846518677170542872506149008635781509777432258284440606479058855750724821732629025648943745690762499401463865120805895946742918122064019367355347932474000182360393695419418481518083222449592726782577499792131045465663180774043591392121605053143290529825394330637619648493032702377765208476931398435483875555098993245969466335918034800204534199866784392778792876910535545211849180380497579814947845730777368619213526979212521033183439507968529245753134204259839720675803667969601032643268614995147355296269130246541316578000154558389022405430791790274741127837682190531235008426575891350056714516245622380828534779774477357251612118668368352577529829462665815078969441669643668963562389159346679164379227327287572311287585432134362003936140994928832419058274941985381140943675515067690378096750483794579135119631583240231519227) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q44 (v : Valid allSelected) : AllMasks Hit 9 5 62976 :=
  chunk (z:=908295511022279479632953168557280794384237882010310160226354213139761867229073301591574231741446833250256926076510621360680261333965914074163611531417818997694467862115872780293551470162232451368107678393831328420490708160977857574105583368981805618490681658046958521621037373441874782363088137209762072744613535924530271532862466116158058027278599200566043266379017279466151843616510090039578626418744376734900305890927855242058631003946110603462373305191879248032226568700754039666977103277459233386546711604134605072856036007507111164120752937672428611392741096062068828325186063299884092387650113179513291049246050580547728095521183913003703459724704669767240273101694575760655141418997369297051030655457806181553774101014219179689443517907890372913954480510211274027747210525835223972803136550822988624546922201017751148048549812327047044431259716799772314077713296884032252372511980240219247647013512854623620774323338466329639370288099598053677086760527097497268133253371624689804425481538392554948453428744099360398389515185092306010952246617782275948293701672152743844137943697597038541575455322666309259439092317388197665392486242678161072836700099974870973515982032499707928075661301683390726102923944577123876272276733108328368648337701689240164731941147656020270883862947921256892975341819022989757232009815905494881361827845527685877936280006291551558345452925394784903304351975425) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q45 (v : Valid allSelected) : AllMasks Hit 9 6 63488 :=
  chunk (z:=89968101845677712411822527033372607627756014875304320498245001857834028307558288248914358391220692151609390261210409942087606358768451559260717997923760579035873941449995882603126369245533452975217578050064014680253609380959021387052425529476472083515836080400150372747868132431462941245035770574758841882150800736041399396354827844690152511639735429138494558807321423939879248717518017106196021345426026032002421638438201571418975736702935229933427828514258954889399390540974620356492394553604754958286856294343541887264665595203604231986396587901201077438178147581558816703227881105671167558885117526083660035754709354487070994341383858646923352414158031627608613117945220639006368205322473030608387899514269547568506486292574778390882011214298988097982765596215550542415896066919780322896136718394644137624613571810565885933425837746563816914833492373525946669697507543940203845523052314893319866527244081284223945892600939514) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q46 (v : Valid allSelected) : AllMasks Hit 9 5 64000 :=
  chunk (z:=11038183152578896878083493439652174627278726098520325583662316516894729166751912394384066015777016202611299567094574108118823517208482029545639368972328861490272943501984223674464297299282171716352098044569708913775441471497083266845993341288242218367125033198556763950103456918071196955801215642199947697924795103625179322420490877669957587945187426470616530281568255935449477147289627582110129853602631879113175979954775938303662813918660054841316907760531551110716690456233627824977296251219942819401557750926110784042828443658985412649895058038003152303499945116743696933122413361594692120469669155340120521675880593884348773547580124463865899285588801481483957626986567011191617352003069100881089529739425896272197646544752132256234784273474128676962176959549425005406049856098143256332083383183938094792493254540206191639167857387176842170717120367875164214892929708809798239955987087990868857935441543208345578907428435907723535523173121105659102402082210549627869384275677603155159223396341748818573862478237930741250205952400087093588907242242268553543472640039065347974632234825380791323483418182962149642881998533950450798986468420474334757195338287991590906782194909928245138664629638463935422529560783988380606861348444697316552137416815594501342165205830930213584528959298157316664329822178310873485867548606500625028265529851322813278259792752652831538858522986348337971520519866373) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q47 (v : Valid allSelected) : AllMasks Hit 9 5 64512 :=
  chunk (z:=14910798558129528704953535614198707402854758483917181957133030927700166216276532911951132015541353677519940099658776604327856343133672609514926090156737383428293561887912342172237521902363395175766001402933016594269947833316740342965848887674481964938171821788531428229840224691677683891475157236721681764607767309070113623852466276171085750591735189396112248187660227668142131392727685697543446444567352168742544279254005930316056196620485518426871348977970327206945118741992863725565657177747193026017877575424187764098779130681452770407879651170938191617141432454319070909137696233153456070957392484549645924071037063473338653855975608777337095078739891336484493035404069297840345260793170078132071713401696135801776890000394370536808508600489451988160874165060050154368999611908864101616696057146283170063795463784688941198416979501867273169724876504426299005025494482765354456423769881024444564503217883147328989432557726617084995296933699138774790678193796363951277156754481002464844561936704446586672505117407630891664920280348740448610720538450502375797361731463444264521541475436633449648745323231037111819196818675274885046163354076542449688445301606496352864939714503413439121183485322413958408298711883432904673123068118500888304111415418279312458558874525198029516471164380863853557547874335179039046023857937200598726121603094892922115727897891937721421595716100978282249629031991300) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q48 (v : Valid allSelected) : AllMasks Hit 9 4 65024 :=
  chunk (z:=29821668905982918056139470060404666257420123772924774997971825565617560881108135037134406962472213927891577811048394139860570086565426798473455876902041480425523944827498399850750654364884427525975751872782637991267382479084811342868792206012758959558437296601533707376003506501699336085452225031589690786598395821873623275756676307505429320319477641678393689811111722717712829344318847228836462287452265643652359400676346700519423432051879704340308538388757716700671832856724773532133733272647963979103294620942236219630504594179899108031807493961774662907501913661648088889514424966861841592590921941992470306604163647252041005794855630144685958031168880851906646729467145082711671081959590092511229352129846719951060891667925530690698817804344252302116387712398053042213224520659172696224875991192237111552559808941947957312952607343923044366505595830296072763942341379183351100262616615643395166563281484645590442734776996762654729760948679444008809409863845099478903785450284140292751604658302159628606213853046682323211168812112208967373541754676880069744428287844712748432328259851533613628706653325768078308517212674398198948536052550830760713625283568291377050656783539020219328903471292900575498780911374231960285684127049289736238232979771832329906628321343268381890776815049855907366155680416379842107101350205031902169306310278443362505124691468224715166882803106201609733149206252041) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q49 (v : Valid allSelected) : AllMasks Hit 12 10 65536 :=
  chunk (z:=1398877774529694133801389180246029446182404227472336010409019432951966053356935942820244305650969204215446719757647960808740736650256049505932109419873525089014333216459331075906423701068533207800668043807321581616083131649701360978294636397236989407837262462337856501355946307592074734332423535782365234842013391743029704522934175692927069173779158205984022545667187572756962818220582697902635434342175114743239029724263420113531420563792245439356452109443207634725629331704685459752693574040612063336517480001191504913699386055423324251227695111029118143320551422228594264238284585576469764510913346509774908494531194970828194780897821837247034333290088354924724453549842135090502040990914550374669591889802328920392462457517153484348811772306) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q50 (v : Valid allSelected) : AllMasks Hit 11 9 69632 :=
  chunk (z:=289528378898399855491258576839842568805524146994014946473410398994439719105552624735650235784750491396931548457775040790748786785274938468984675751199601118125007573756818405843052475415961133137734572134467491156517665057895748617117171063362773339449812835050105025831970063145832493731438881181540355710974533803731759978530785695019744509801748899321912465206221874072930253205533733719951647290253416487755397786886920983492524433228347261144760193386605624026019271647724353746794427111695008489084247567724875784186045981230584295369295869945428155295653979162128822264619119898607704187364728130899777573214355820) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q51 (v : Valid allSelected) : AllMasks Hit 10 8 71680 :=
  chunk (z:=115896270341781030328747848521578976473063900946269309193523093082584607712451121436275223715675934527192406419394637568745084139425675851286578240124618106484241235707909558028159859553400805815113508615650872339716008183681712290845974714011951581390351002261783594302958412215112893607803864788763854755364574155704986511351147742229499754205109929227356028509595446554521373360472789220832565246801993703683582180536997189201378512085313758495024948185762334897224850716490848485248843915256500418117954) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q52 (v : Valid allSelected) : AllMasks Hit 10 7 72704 :=
  chunk (z:=25445402541048631469393175298630426049459354374675358374041218576635987639729561933584191774708092968920911450437667449783003284020630361533074745681578722020108381207044279999176466009739143378667213961748215440542720082038050044817711929976300740506530220747963253395196433839541069973895941967273433969018929210196045350944620792638191199416013149941928314560602767916835093978558315962464681065617611381413993790097046587719685450777957100522192871665754952230814590816139326526858292538598889640591562684411474780544252760356984464191891593346408307714004334108347484785240921429803183597076139679274657065952335206270275767338057731681694558609093832288615751754309066587524911962435059450348783334407995499693532524643607965839156445387302172762609271618678097684349135460086318934394943687853925031992348221384928530714873480996697118312604812726607169204841645629880128755209692373031871140737102547353156402248491341260560577894819553744441859634780191641133040279402039823730507570327553847524563990344367267845559303775428804446519348236089410389830689012416271119455346296812165225663544523381229137876451684015389838102677599000981684790615726621704619527899290632668174526606885783172311138052315631192419279347620965330731733829791847020526304250700784259878834443963501641679862788446742298098606836618088108130625962564184842437689021812442428) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q53 (v : Valid allSelected) : AllMasks Hit 11 9 73728 :=
  chunk (z:=19457500391250739721317392998653655061157886672276249109648273349425700116972084988942614067934510581832740614923117671839890426505606034556660702427849860124301762101414047375053122138711399998812630034985622976515504176617087116168216891023131340723127212744879926853394315368523157488157511993942676664171126508876803858251400027669766557047505033698561983233855741395188736450660320148632765558799502925147596165853393422008567656013382948976149272783190884663731239854783135666659094142253086030645212866054629270541651271695233521997879347692758086743168872880825145954294389859742975347879641260184344329925193564518) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q54 (v : Valid allSelected) : AllMasks Hit 10 8 75776 :=
  chunk (z:=64068993931215561812594796633449889915173659374167951115147754152994367369801096004002612993251346047820449404682665833881266152821098474632022620879282682716620185180043729382622282013432188483482462293005683327963275478852901335960585405479855141383683417285512275282936789931341117748239512361843029670795294003868542021237095565428394982273788434370502755046606381851400969212410278554994153897434871144142826910407257078269238526915641918182291643541056059375401372475640713418406550992110840898183889222) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q55 (v : Valid allSelected) : AllMasks Hit 10 7 76800 :=
  chunk (z:=13750574203503205758352657371603650517587651532314857876679406533505985101230412673420425092150108326142558851235863686094256030393832883646392105094848923639371237526752968804110434665370529705958475648425048487849776714629637540570451056412780820212045674174060589036282815526323252929094201457693974113332065025009679001272673354714487288384942096410589961321019980688375896419247848040212754298495861499198788454481651681816209110283333935405921230505850369425492958325973892677579624183721705095898433500397700391800050972906261974160798601584876777363021212773091982038424482390373747569227401589697594882533990628168901069953973651081773948739992640415115338419994613134852119638015380964344175705822563413026765137340947881524566780122180674595737407418831874147101095727543157284041695853563951841573431061953597981828276874088128817953521852103187859949157718911420231374277428728653908248411725918910196441751847486647316016243755255037349841099313311669261441348279670328686895961665755202879580482638414702169167990632892985233820619910041092632453285020090788747881408692224921830897569866772172591952963842652947481521413988245106322533865760591230057850106575928265540865886879027168865763377999559664296359242381722868875167172413362995232381407743547037850292953707706510157798360121274523256422204915339474363619038254169053859321023702440412479) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q56 (v : Valid allSelected) : AllMasks Hit 10 8 77824 :=
  chunk (z:=115896375311790904611260941187512032576545832565983395997289239649118653614689725285981328176008449799109094734763374804936639800814491557184279247415777856978381659434533067274944587682038221897667437817964625926981761539568860595552201509742296322694708748998379454118734584096815131512385318701783403561407118450352717712760211165270229589413975531131253920046428775932699441862284345574332166279975523411461273557979782514274559181695587114823026824362858099049486631271505732341655100437692639272632646) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q57 (v : Valid allSelected) : AllMasks Hit 10 7 78848 :=
  chunk (z:=1583443418050430142096543531211130396657014540957267866819754692448257730736347177173173123297575893128862928217001399374959349351149493466035046575404418102283863324173249637588320461643926117011939360966749668928402949677321316453518611796144631501071426675296774567159800116581750850563448179934785940279307703707399005046954573648965589768903092118152553800919313752179809686839201177875403936679226011221729452209547618772989698704001083431088521935289328782447866946639117042103246762758664625611189624910334868752741160482249242760267381363003364943838733631398482347509198683636874023350771121624301315306685977504946659337353335610564741667087500560480033236013590531907173154179991794940670635735630423863524834526813408317773769407115476291381834011430986072399622788260592093771267843895858087659618797995024192438693671909163795811534177820803800799485772253832835300313333589496416439582921795599513181807381169013984774272377071212495543872300936293737502598514501160391976519020255016731242585111510655926570133758156183063509585888644480961417227687204891200681980466012208438057797057396689496794566862575172040720635957146792364992560154416450636160679370018335552500283486808835234689345279496816141021880888905000266062178780239790199701519734594283135775849579753064828795401059124943205773110609488739595156601581667443029818516306719999292) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q58 (v : Valid allSelected) : AllMasks Hit 10 7 79872 :=
  chunk (z:=1785631752106849396257310574592199447199732501539982343915394661646879134143166324081720225183082980890451085872170872656298550030840054185259173345310437133915077004219041380394565999841487666770126540908856243592773171057581042143093210584575909156594400755859222478625598849430490201273585000331641532871105199616787857562696795698473983895566569433293453564411056515071870932759597542946097342882769436732054216436192076701929165552673587241934487086963908346869928274470160057631277746594122153899288237353218953185461046779324367652582139804750728412942579470340850150259060805892759228952799330362315519672595111428227746807010097038262231127618083583328650900637808692974432493735550633988304165130568209903580059603754581970559471726137516153017379528322044578048468650760618231845326915587481189985472600468200521985951150812881499666419277080246967300477277591107427421323995966190771098926493188588046759593598515427148080466577078373177128815710797004137561473898104190450030968625843171982771285470204423945271612052241357522684693434383457827295407943133626319346725754311075656721893144030351314627425016369453476554486812151492788061794475713494635025783367333009105363805209041915497363163160487558191409632487365625010925132185220981663240888019602045405820302496037206306076440160949085902109454287514643561456193245742026399690845105464280389) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q59 (v : Valid allSelected) : AllMasks Hit 9 6 80896 :=
  chunk (z:=27855647737615543696907900554158082271452276018928574557993179188621771268045132264100088708179419046764147138966289670192405604006134481453789635932053221889233655858840365897652447508479714756934473326164324852293434178097049186753900331243705840556278641995377122907220676496238706316967314290239325024083887402577048720547011051690064317251355971286525084928662604467982193148568365665604619291318764823006400667033300191385878732861395894731304598314819279939081061280025001074633791255154896600126320548500382940257671343886609657435467220421383285914449100731933394379130681016285767350141099758463739528560654223988277830856895916106814725539922004374565506322644314153968315664784484042602790672557870897748999550800698080908830649183366877411481741519854569001079914272175387498415826631316383871620733158298030459817826225648604695987024274712549260791602051774330394569804420263076727175559930292590011773756193095500928920411081570403157010) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q60 (v : Valid allSelected) : AllMasks Hit 9 5 81408 :=
  chunk (z:=702473843511703305379065907656389160557024209828759427781533243478918274934917427471321996485370719347783774066894656252453422561665273614604382840542421542531996196644056012562372408817026014607252932350549019058567312641014442832158796600697117695300753940623267227401015145296424083555868325810558357251297290910096035089292700901801870555917064558699521458935533406794449343033515107249186232146259399536791209745991676382260906051639338038220502382156520194157919245758279012274458430971638293895059425427891896673174599159083580229011277961027239947553902677563728300525172721987809179545290402294268758192299340141886886210130501278748719754525877730853927066354150228731845120237349591325561613195921702814776303031910641612532783360838771847542471088648094472594620579430966714402267715123803072955596205280782916426725068004817993541648608860425054620464952871937291627254885143810299345194142182993784662768703047992607118203297635500152926849834468493517575297662584764770555485804173935756877741022015483038200813405736380581075532849416945132209817928163641066660199505741562340585734237557689844378982055740426499586764438394219520683079031455378110803749246976685081793187735524231011881640468582231572931643912913823015078348628474878882933186477966666394806765706501639644393625838196803716427553326264238142250848117053173028844897740031400562433434086383255442430620536472166369235230242460433167104024039327802) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q61 (v : Valid allSelected) : AllMasks Hit 11 9 81920 :=
  chunk (z:=21691228124012109613409101423102267232436060092966604767106877091221045608179800252658256082172460529206140843496608710674861710856365195847267126016001296451372700622839361909049674980812804440454258505349089749208824522327927498515015313788434866264934428825954870755080733291359295345882216359120821712634589705827778349206284752301362992406793153122907993550225648494812193239227456603583807895907786010292343657779834247263604849141621312964867356038375023730322470221155896348179095147461945506303852525241285610706659841896796858633758658042933752564631514547361672805019491703496669864349781463882698537166928478572) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q62 (v : Valid allSelected) : AllMasks Hit 10 8 83968 :=
  chunk (z:=35676127257766876483231741266180000776027897168870040770831571835765911583488527887094602180324882080538408156620662962588346726314741122076877900342351878779070214853883140874069016505581063841799679771021862000842065560819976570912896185750197879336784067665243292137221808614266860476084707025377216387680317361409712073443773312400390357377034890171069100322795563489191599981293487715979507874376914115305776003463150409434010685067912802029422379899023477645234955515253865447876868143875568388225237316) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q63 (v : Valid allSelected) : AllMasks Hit 10 7 84992 :=
  chunk (z:=485717398035819285412609913093084187081034926097552745359300652203404841287671289087005957224692709639606704978858501031456033543576751026047662638524080012587884249411103779817580682257495841537587463243266430733561802959869656735214612864551641215206125237470703995609269417609119852361194331055623800031328737781399414812254534020630288584911410814602094710566286970584895455902747376707828825899418635550197150578971852505104910813034581340974492686958413373870294409187412669134900319805261871352491836670974419317896160280780522679303277326079391628789703395934272438137349658656272504836267136456444110836552897635897719780010979509915781974285307504302615579843195089021039796463085268592914340379552312794935020415273064119640875580808461142317149389282029622797190118257305594343786791714053897842877762499069393328098625681692595535709312895272155118537076137015332448964486179602619874706833004478554702661140587532259504242330913978798775257760921351579523595684270484515326657957771401156602947566113320379522009082133689189729743248900535837789828881771918351174483266983014750510676700499591465861573959361590759978105928196501473032070648556707409076437377126388200157298919762158465254416103366813222143926948036604253359082928704631013475771800176339008308207646787161437407666924275457919848125314239719735871869413354952417927345883854405633348) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q64 (v : Valid allSelected) : AllMasks Hit 10 8 86016 :=
  chunk (z:=9134038916028851272048880256638128233568997048239590977189672316959846716739885534001610675614901373352944378280260561885131219236744748721211528432073514099057027957244622829673838698846679829511568575523020840146990854833368161130205916048157828828725449210356886968078184650416504788636253011442172750457136862140793544371213682693904749913943525817559401342767961192122495110419681888639459032355895695896372648150147982798446053055904976246285102893193107775732757233476749603665634070298414013950067012) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q65 (v : Valid allSelected) : AllMasks Hit 10 7 87040 :=
  chunk (z:=6333776601006566110868437024712028880728391577279359844778555990762919492530567738510382085082509447875484504707444034788212920364241283982803234530727333897423790060617839660291537017809047312896159080994027623799715113784218568532609699456865882507307533515977133061364350798905907699024982657384162086827756344313009200043156138810477553906163368723345434634654258389498825533286275319462154846677343371392818979509050275319769240911155450145247237496145991247399234204996289514956260079714766255623076085713123366912342492949919894034937447021561398487981830498444055699887769631901614461431846330261838785653937801293836406688179982550481511299750017357193531651728446722137542270914872501132340471221660567331830202729186447929300212945201455446768027276677916726769483875857301514709323871010788923399777352076384376882277393383163888052429461574778002371116620040364028780252069480271959618195713676578318554115397647869168982695441801936408611731663026047389425155447612188630498109135004087113745829164938887639460534359631715816216457260216924095636406149645699386821985725663065027758099604609233256765120165583528582661504755593197568032935356454288392529796825140141292480962355130285635100344438518713668455227407622583119604547026502052123866081844937526116184423276451355791166356692367994994902414323723345165033513238758752555455444780949833024) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q66 (v : Valid allSelected) : AllMasks Hit 10 7 88064 :=
  chunk (z:=130041006214361867721689440930213034430849942686907324732107283540584583536536385741975319547404826588650895863024064426671866919003400626112001731060423900731691806034235905585556211708349081944420568486567298358792280320369219647424800006787381860529551578228967885896157516560114363246291020465867827086984609541357296150641612559855766320287625305323416496493695810462370067568795779509830085045337629349965253061892093438625386010066684034483825822319266087406820527490747273861515390330115900616395275551649582533361464226999822143106530849402357436455923490128742133181389756939102857514558711755947235655543603695628929133301552723654329808011957395249358341579986216237704106805202740702378810130358613536728719784927620874846271807082162213265197234286118627199179712346269405333281813047071335799821255604110815995209171882444871850512273888207312253528577835362223220385293847565256000746271011180826586535395782177495023167483881470468999687899860268848060682779629156189435493019083440938558709180110737881054510183999306536800232420601066851808841465865028668169544065120092081499598725253941632720631783118806972080074825978011917608006648106910400008777695762720948504672341353881935532133407271380581540776846227245294934606696584022952292144151536548478947636050709410114408637211632749399160300944505280331715761253179277752668704217187091778) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q67 (v : Valid allSelected) : AllMasks Hit 9 6 89088 :=
  chunk (z:=78598858613087723215287298851703570031181394301161946977092638813877419094723062507462999250110991258295217984536639407685856512905344805466397710622779248064151674602157425559052135892034637314701715106048438541468014443709592893153627047570416166703397712747245313145079111647872509964616050431256798339681603966328649674543789766433759200675907882932301295627208751591131330419937127867582829807705981844787308136666756330198239214024667582243031753686133911948847781390740153396142448912700584086835578604434344532047328945191291511658415457018170008023852138488433337619082046503828421768476630887717373343865394927709632837365469324194617962447704163724743379425537671537763228401752796008434823161379734630979250704620432864214440562554636983431527253586570152852234517663302849420183960101353598599318625075286949004891996406521642463881465639402189802051343662949415786014893082368061749599271870729463145452355061293302473020380377129449686038) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q68 (v : Valid allSelected) : AllMasks Hit 9 5 89600 :=
  chunk (z:=702474169168344411638944636173713703701686308932998493460787082368106608690383131297742126003425482706714409241954329085129134863723945159653724702297135012627972564281891278986972610960868693133232506410561982305831763292060272203322002789099681364976790309014295877012512970132523925788623632551533698910258471238425776318585178768231690331066750536734797085234265740871069893231546934622911764397459860052006746081316435460911306753731194333866564641592331351380992543552186730652258963821239586282179826581270529721020142030060502891384035092780745961350687174173602707368711599490664711768725381813643220159149010899745410401502820314379490509373249107141025905880634983114790334422670617598330445160443415093185314262102422801189854729528261568807944375251799992084000577165702933414891376067033329021208343604168303346616037345007671033121126926004986233918134726501159000245807344628880055756463399940214371473007839672972322117693590334233532469274953358975725661406409316642260209985927508951412971215807497119695554745648768726123154090867993452242607574351894454905342398616781988228837818121781411889766186216090801473355677473187652944249272345810069100143373843837801656194447705045551031499748925411947899548878570272490145392241116843253550098944651383578059362043442729229915303435204078648996825932589190787429496769840654217045925779378853194640764985141108568420604005691511669512571606945621139760218255394870) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q69 (v : Valid allSelected) : AllMasks Hit 10 8 90112 :=
  chunk (z:=597858116962449924018315447926140803658312431800373417866929220582784508857429391717217994439595068335710514580359822922495168379191586483546377937366369435812337339250562099093042053847883682477788099644561853117724296285505933282384269986214961879509888752546221412907779301284161878935938311595634550298587844666969240355360824681409491816373623289931442179224814894703854560469519453964178283966917611715957559273129675141592487022770547381105473308210597982021931252525056633776197430067520952505598278) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q70 (v : Valid allSelected) : AllMasks Hit 10 7 91136 :=
  chunk (z:=129935647863151691079781594435576535285382028081862980779113920867529238959026304765137460190992985598150306347613368850090073103080171737227816818498074145721485385209808223375694418046689558331286426862128157182770921597102426406414930550486006792755142911805440992206372488140593256276906591743238089208058743814937572258960538838299354300844249568295265256259798194245000817392073919206875749609354323357853558191933171953576831336053386684185042688852486262768731666128205327824157399797327472072623141378086644018390565816646293534404644920784633647126382377082893212794279407467433817571856755611313681096299458267289667649743593597145474051129514877054871266408598439934630002931671467421904664997129160972393381294439539374917069257730802973639320520777151585969476058360956652460710668613108247168025892326155936024749474550317491418911200726626476744455635947404166306489098862871291983604280558883063768979892211045862363831174270896989160743254288145664231133115992068379721310699766113410622680836567803249130271167542393517710108253573700940271044420914962284058063149195164539245936630642529578477353865088684029056896218844954615617048235569870011906835095092900758062833013750672153717759576460733513745301654041846613530755059680917011342432638485912139227585383954621966674925186565354108327298172594620460274138826360472182954578600188671165766) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q71 (v : Valid allSelected) : AllMasks Hit 10 7 92160 :=
  chunk (z:=2047212543711362760139868174019805218526442878935413693590864151043559478366140149004893481604246814961855709812208210992570041408593718664457246135394184324298734546889612283231510790372884013671830334257549437079984564262061410955761323456267281672087735236688679746224421157161054203095806552908967330571571524200334239721256635450180721592023757362408881902510518456762427624858206102922255331238152473778397676906792411428677656329460987492401238481961911194208813635289978046055357772577124265791560424613066536964542432828878007763417056884203934790607445965391814510929804524630298367582546452467282657803857381295974755729377903956642278549017201528594071651886652572634384896267763376355139847935864737905375843297747056823250412585174090037765153601337420186757419107502708270546100733637459564377524179053650470617930137812365145601798178840546565915458998316818613944212424684062584113391787581161983339724238397537315610755780883921435990872743624361840764779848825806519085727132868985695403792495144044829550645141723748764204900504702237309120421415371017988338157898650057136179671093748329173198294211970353607165517327257277560044468250893121196857300486368299921154267291861587132916986901665980474107970118391081504511053512107411346506252624292907434785810841965352132374159282774762010827581978506704011848309698402429186249174836999619906) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q72 (v : Valid allSelected) : AllMasks Hit 9 6 93184 :=
  chunk (z:=81352135225108114718653762262036756884199722817904465073629521520234231828142248620713411344056456345506146679385452273794981103302494904942691625866175395591461218737937806567231493414459253991188002559464985289807125658600669181371268492241768251114688317465568675617525062172934934180391552600995440435281504348770174430171426821439950166006495745204120175541477867886130375287152187691174891445004225421102259007630013429359828537307092727695634962682380070932264740886382646449156969556548217401022709604598993951272927662472811419843260952211813457759074568765388043078158472350792433885817062159627328190915711714234875980935941772508068766751209544993897806528250322428414644115680027557472677369545480703146678424385860511860228081260783672668184787750171152235791674456219399534740446009203463357575179635622887235384020726441318326532275618712048761385005750756557216769072917174466549069173489570706794021119248873376026004239544633290916886) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q73 (v : Valid allSelected) : AllMasks Hit 9 5 93696 :=
  chunk (z:=56083709833477552952344352729842460211419186737319314811671723851581423986322796847350113410581105715161839687004027044670569988076122193335862947237494439816021116569137093225340097316550383685090544237608590168260988529241154724503652756231029046310219252737720164947400835542966944363267243069133760436788048244738886608910234524845701577169575077677749464397621404325434834627432915939793770151620942623995380407978033323560164277627263628432925391184117704908752361120105812657590716545231003879043776959667203354147956344970090774925654592066282012042207637271349198242701938250145428832214975760117262811900837524261308235480080114969157262185026053723308343341392328826781669741392660741198600118772123515125230623416103422165467080833394187809155499389374470429959020919705490052239033625560578546089695909072268431634204543548976332180862055679872962360139650739249793808538624730838564221159070328264197086019651282557110252168878581869283223876557175618611283174498937053899769773379147296780408034713089521609306864747388371903025068483512292334460496423346911134701830345113781149076737328472774857505808308029270847180829606594101662583537532883977225208442359899887289677789882234941899179717412124195210577108990837657128343971179946639931848857042877462456090113253894628552218539967925505295627588105736042681668830024827114315565484548084891102708720848686890033832478627101929645932193810543087579946467854386) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q74 (v : Valid allSelected) : AllMasks Hit 10 7 94208 :=
  chunk (z:=33657425690306765229761453800974346261029688465774814596464079601000260476503044051744866634112524753310331841828447654046025822731466062242444692700998098319412451549686365461668943917370952642093711054610527317470093619457118245351939805331778776248258832741790743435864747009407427510809082427406469409107051388647758499754780943154461766057107162972678578869257127816091641364270701064736333431318163720350780541714767514076422139792191281636934212311784611471298636585537555753642330703544489015144853180179360111037543519136898888899818054488868213123881588344570601607456393832949515207724603480904293720873149832984045620087330605773329172381482367772294457896723314263796117591769954550011047382285408398067735557772776154447703634510675136032258281547773135209432508985991280523345339096320353869850861127791869281360118645404503874393595280856397301382533749966711248511279049683342699178857675805496714152817099250993469534661946130470481016832906330835828588527257133931599911293826479616724011395297727698881508160133173485315470679922064291721616215069144789561017624376316572172732057862640895302603819005040893603472034171817801628048319460578588395022740924190674180982008047886976284406318713864293365898190970509166603308257937975353319904802153008578504232378227438491703615428426965454765527468551479241486018415532077866080355632884039550276) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q75 (v : Valid allSelected) : AllMasks Hit 9 6 95232 :=
  chunk (z:=328206576061397355166659617567093896260193811890274050354984967863774213340224164126960767210066159539831800383713288869585627758459677492604197919554735668534189325706067353512509936409882631151965954755268716643429423903552586925111334717108712611922273961174331261946157046730649708513643113942235462385702251621831093778715964896038646907802907776409631689910495664734122587447738733440598043707247269391888365994755749306475993122670625201501617193619050484369533272043132416063718529095892265351567310071710078807179571504713780112690459595655391607241296372408763639983380345246707660987821493817895445874598454880617652309713199953117537007105767366332541311971193065433632947289448963693373683084446377293777924732764857487737066787626540306321953326235092006084144444363819393376085004506810982557314205373390396900416085041044071105812143589685513415469343008795861103663875066274454017404646400974961767254234640427809499300550954341499922) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q76 (v : Valid allSelected) : AllMasks Hit 9 5 95744 :=
  chunk (z:=57313054097944481825828144575459563457285592604787077372600474358334253597930493309009651106935021252171776637166119059841632533138062497022518441169469198342041479005892673890002183033949561168905567450808424254573511627023114566304038455221002750774992553538247127354160229506078690794685948238759544554628701477391516281357479214181895027371423016414311897417439086679144925130382194653147048622055363867471555740239733356523586868158141643683924296427250597221674630154255337227696740572872719016329019177089590967357248612362082845989920694890354346024179817179351867108316909542809528130450376508673529798343779534584767831633618892061866211092476636222912347534316875403824898379546703960014174441119902946388845762855293303840784417607741625575062488342008717782288106787157511980115241425209520662507735373395074795474266337293801560427098385051377402802159409165840195036661383184352134142256407305707921018129798433895088718851419215375221846100856859571567317203710919599749427950483402596411201625292290688212627755755823660522753152841972596811647758129530007177576282212208493519043994294012436688295118705023718140133987845909277118946460527550996395974531659870051049196854510414306587978920255189461602600459062211727963503936711657542370562661083560631447014232336581844146547685768626559476156782589583473697309369646309653980767073615058040612335677183173703480699190371434279295523880017143382944053966932020) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q77 (v : Valid allSelected) : AllMasks Hit 9 6 96256 :=
  chunk (z:=20338047785037708314796296435329977924306950947407124464965038691165714034961056415858720856902872501407386180311429034841143907614396269743479793705911419777498343697977884738874812595293986951560468163898961869864863333074825609077117683602482215945891441493760344155920437651072531171151232054582324673408112820085996774500781600744006767452881044332883303451772690713826684440429449417827137275833556377531602048111698352755298213752990735351491355563049472323172804362365195405604860048831746407984579382118189385953558514917661519294561046154806775115478366259887588186558235446034615552038385492409390668640133709863498364026275264821378215532362349035982254971904102171249822802871558983924131477630907542565302773882436609149535363167059326829340694542426280867960381127158883209304730138266330126162605838620403318562803940164626161633912191756819705193073525831733288544706663761774967485929167925052493100297329750238303528810860794280018964) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q78 (v : Valid allSelected) : AllMasks Hit 9 5 96768 :=
  chunk (z:=3629619154141436822563600359672908692627884408410287667649171992393930924350389746533588154360807624408044393908478446191025268325347076724421262328226689612149081149224219909554588899368348315542776474711227256654960581775304880992200054113058761833253790903901957841525212031082800608246436878022267095279906876656994441491787911008015831454702605315270768819951169551227439879104331059674765032463784133393052093223961279971767707085361115349215568162751362012902756053946315479685055442261352307471383343423886425920940273671191295508614000812868204995109088276571470670668068174825518573469381222982820747309927753868043895743288646056983322725248221184753474524127508337002937210228441157071580965919198403109081183033104221980585000008661764209154131916238769907189657193040072509397044012068682602465566787681368167680275843646672608936170955806609810512219711320058897334766445473603473380890956557840948516583069294637433087857411865798713150899529214596245618002427925611353372897209002159108513900895793193975109922353486468368215526482610864447457943373830397418427081008008633561033733669998000781207577927661729456796967845011621602001922919662999578703838631109923728066675095892552949067819335287768978649620036235764096894448793732703545738539680639268801489230435702080473584543986364567256451670620638035775487793733672809380712126527491147177475546313840200717121404389542855624483414333632605841090538508126268) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q79 (v : Valid allSelected) : AllMasks Hit 9 5 97280 :=
  chunk (z:=931646833098759231565201286365464065666402127568340708978788838764661225072358494169238057222479169752282035027483291300067610852622597623656268095335469859960727264504224363011999075163240446747889473713994381614524966203084802611571153382376410873600735108560754161410525505099492678452023337006720234333164272136001747482279015769565519981964182090625168831251302809283602759623789684783099828016647198414323466250792953396991615241818433813443971659037479688263335939474052319236318756938384831166331520663187335117621818264304263586372550754072777735754044160525986794718335136916674639673555731830996970428285618785480272281189114035528305078257338478499350928872832677699330880501007620250101652856764893886829380197747003664261449067239539496048838223988352752409501985110060451120283812266174017476925462288398946298274702789653324900332962186205040103305581142843885119475289376530107491616418240186297817208147295036100018964914135095315009899880838299699792621944061366813239217472340419114057214483129246811171346952754990718874101161979313518959656917094693777238821538960982880299327779437924988000357784578614459988363130337059895395430307941641956955217172053395954960280199639444220482952969163639911189558842889515319818727046105914894413424748045592204421722014456844260577001004032180353029288271120959283885067293636444797078209092229927740514555688011624704767611794278816451119447527637342864633318871664694) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q80 (v : Valid allSelected) : AllMasks Hit 9 4 97792 :=
  chunk (z:=931648313970502544978005257934751805582344509817591619013277738322808254079099660149850481279370469134616753197322255940504941230955257723065199995542991266128107443914017434556853316754760472445230690990725273285657017473544563963119087057841116913707740086991040788399762581061327693091429916517133535860338647063888089860155405260549996817472611427083887178299703207078476202622559746112650021898270754802931707502371839002301566506316817222867995820557487980510415836674076523778538169134493046206444912037215041634017488141976048607423007066129767012562218684293288608644215558874099715151172359855719579699277878102575948181163256428447513386754757428481431495881310300829404730620736207707631319485831156231640631909923504180214743587505081310362005610218290906578241845428234419409301097024766458288243313005147647342100562515385557343489695505116363910505525462461501023053055923414657147357699889022101181328478003687676591147378732946896663311740435389738391039447062165236066208404085279505983364877747703809950345932921751630741418847208299569191154925817771773133545278181041366738822740554740288666818536851071205601046891876907562512699969762689169768384704845727299163371909272902944952277466384690897889702641655426216350498417264695661729650922278027735199628679053727016970750672031903543321802553336370368347134957131006183048206242883124098012431888065954099973616599376401019479527205740076383019357467052618) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q81 (v : Valid allSelected) : AllMasks Hit 11 9 98304 :=
  chunk (z:=51754921977809244176414699452668593044055019932814542060430805129993782823894246232992947993941044794968160507476116017113589171311702705794628757783191894404299686134623125134691854586259156396904667150929220193725335694726382317371785286738520328375947074642379941416545211971597852395430480593295857451175517580714890288507877268650898048465462250734509632913163082950039643646092790158647336107434490832583850292526340269636632419188212230520308825010447038737343510176869808238228707542145816095064487091135693755325327285089271822827635108910696811053974546250795128235878326254289130885768646054819642341929956802924) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q82 (v : Valid allSelected) : AllMasks Hit 10 8 100352 :=
  chunk (z:=340544587430647219631834932852924573721205324935224073514322090122678692264606935457375390301114941535261081781144144380271153223310944362237740769273092886225674249632593562062535129501117002540303215163200138464793741029232242390129267024886412408859796799802134058780921626615458914162933742022801890111540459164881012940626148758353273359438449371389255698582350000282609139551906991173404069141189651792096304613188547554534854763333678194990350721873956242278335665780023798772261957815392646402370044230) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q83 (v : Valid allSelected) : AllMasks Hit 10 7 101376 :=
  chunk (z:=573314248652000168845945219840802619962377938373513051773793382314929618872612503059869709668866214980982494283615510836611135613972970237863762731263630056167382073798642834323547845269880122609095154733239269387166924937020640546783352257725366540437145292161769647109264123400978439545763267804415823725222525008896543955629575393359371357655523961234424271484858061856593585280690070487177406567204347903359272462847856997533112378272926151497921248068426266572275549177193166116243943211463013561261147440850728484057876424992956745498628126210150512423747481014182785817210610986444895391376489375257475603185469034400475398440733443150629605660490341042230805103329774784467777092200380934774517155670427017536434859436623907593121965388759775579333517405894136542564048930306371009660721176427631039889752918924363580132838868462082141360517413915656905875039330281758130984943670479642223778578480451413244348628079484945630455113726701745511654064196294332840704198529869387564469521530481757181158199822588271765407739070467480299628486360191429809960973845779435410654920313351265002165931992761277036766342495352228011644845278442947169201764239539808122823976269108648207783340422739710297843871749525515989836101823390363351060841617138358514010427990525389931148889899615173285028334000591378854480898510160799226845728603026433100875702575262795077) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q84 (v : Valid allSelected) : AllMasks Hit 10 8 102400 :=
  chunk (z:=237356006290861431141699135708080937400848203283941601150992803057170570680027331995827475078806173779401555797962270842110730108358613516615011749305988124447970111484871147798290520150979072809961313548593202861951431603599147497511420786088096449346582306378911925233274786377656899083429513162327870671002347213424407884237012757325806547539955753215349046785109666595249616358383053137637972521708427830858704731342227667596068785123585936084609569657118826422356150999284563308509312233231614080045154630) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q85 (v : Valid allSelected) : AllMasks Hit 10 7 103424 :=
  chunk (z:=1621447606578560244119060560137593251462395701007107270041747139347303787473972689583330491297360345580773208319601897455002632352133566025509466463414682618030140524292793374884298482686360058681669469138051390926672852535742033279967841331397631633590359015463231686162205605935316543488456655677004691815720076040279426900777891431809142987189186767766788844805366259948414305501159526229044018276592579953690706472066120085493329568039673102036169344130691520603311208815819387016503967762326862969284823817379592837661357468257240079738351209246033393791763881375427344652410267847851677597583951816167433828408891615962561395861144906776063696935549879028961820139877433491579075205408193101278274315132553383483481903164478205548600793986737514569460095284241642001511452026653020250475139461709230626278465488644099431401145908205292786923929815509169009153083983879007807818753961296880051791773814578165418373214358487650176391176759269245832528555278817021059985925790811903091085138316032643935601799260107600263486599177823338621163724909734278242970974703309217385160701993051865473538344859816949421957107932686083035399894238899478590324561205276919557998083580331540522419108499758506572010670691727507676260632659520186735742406828579080451674483447142669931295473118716023519576497765261348981993138366105097866936757360309020922251418997058635078) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q86 (v : Valid allSelected) : AllMasks Hit 10 7 104448 :=
  chunk (z:=286657285915113140612304933002556205036788539899807740455433423692803422769076385488748327618288452182044738535882994063565567412529359083615041964996857568971401091067861752283688977742933989959329669681246026524032700577715171161857530907963638495264814199405528166106620899447699784310391009058146327463292771452400124002553090260852770794136534381522012265252673050579926166945939137621180903494005384338662304546598940457638430944448888258696662072291987633164083853336420892054119690480780934973136662437214073916781383793491968811176744544536334815782785416648708333772653553240354805242094381589398368141503627087487835744974411766620870449907626597699293539434012824507992011833394628290785540320893749439043861450671571718057563746390308756317008324397778273250642102582821469556667505400790466754412943804840783997539271318603745465109857644506403013365567084587915473491639821753302002777466883854350272404885050874797808273224016172519630335273231214602022114224929653439771331381188434181693073634800376863113344136265784504388266344057274375645399419754643948869488131866572298319814101308622954316127142468118017025575640061401389526487252624617966915353035486783412022181734679954131761188115434260760473245087055118138523694077092761120861368487214098693752613327592756564298497337197406846045547714943197397127781776705213041860069226803248432454) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q87 (v : Valid allSelected) : AllMasks Hit 9 6 105472 :=
  chunk (z:=2977018610947031457224495280755362867511164156904398941789339524805040945549464375216011790594930509711233861364808177203281523821303104711061670060145813337331638933947298703081621032070929579521613178824469091661078990429809159250469607676024407042413206013369211797957724730318075447344084636993225783306100413665236565095439128998304762630291939866297163073101925901621413340377251841273788024646478527207011483901792293876856519144830586933196145897651047002727924526053310235710765285983158487813032743672180421393084995087180172949886983274533330675448761272807850577315117826601633168052835989660910095564962837183290231907373374766892507349306036861418817513956753495960011825985506623662447952456261683368397811327765814243041355579993328930202711251279740112885698242729440309897878172124975546348658890944798591937271747300977781075097231889526071365985255085589823575021678970597596541188825041904803741641707189330903097044986484472405427221) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q88 (v : Valid allSelected) : AllMasks Hit 9 5 105984 :=
  chunk (z:=4136427364357335266140968529732243223571515327394273359719088076995929449133027575171778365115874354116476104523648868412974487002793147488911084446760659022443592578876755146735641377543187371997593139424639431236912625431466970561692735331430293452779830769802957455423999851032781759209851505452751889721673526712439277473855664135490493104284947235684233011861648377778679301142668002713103723805902808228104824115827655671158719428963764969890317242685899031135408473591764080902730100525619262811635279015575091436106884392680670699973975794685044135065854386808938855412250607537806378468973306093959959041716946088571854783693700663447886018714821423608601169527492645658596990380406820124442053647890127356055495536018516180536308316376005033926766978149830140026060976650298776330366885136721989431483361480073034320818110316657439075151112049434444882395132417372783701297925505798652181482471219854842701154399687603546782724934682519568581215695061161875360229377705569698465567288232717768165501579209132332927620315470096670625932459642269529813276325382444333479249716070200667794618641722100903251335162522568644797643235617097653978231388999958595592442656805268950739113924505275371372755036320831303984447075934258908346849844476632366559424728023412470977632665086235702686095109108487219212656032573009787202787488768263927489919131393722073711528148339152591082298402092350735092634065095756828279289267922733117) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q89 (v : Valid allSelected) : AllMasks Hit 10 8 106496 :=
  chunk (z:=180492060035992766120674970719411596598429631638673286615275941794199305386954044211906020908931619652189117684898223096157038944799362826878292094093120945040317757473463542409370953631095909435268567560737771698213955978363202330587706251546325353246380373738212383251926328085682421216886058166567312762053271104698426671089852770935349311728189945985804893420411605950544610700484543071594138021476392066795893364151054227081079356916774175150048252137885390468720201229545080938341483920604802802930549062) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q90 (v : Valid allSelected) : AllMasks Hit 10 7 107520 :=
  chunk (z:=3891205466590289381219548353707938427853650311686773607039577348886375203400920841941407676756469978999766534284170085882474817705386487426581691221685243218039450419947694074207076851525665005862882970266239191606233439310885009609148792993819960604027141823990578153651804603603833965073728755112544368104269021410667723172802087890575516249780470902568561791008171027253789372835437588091369274937848619771569570335126231604580353980280819470878371801529660716287241234110005184703102523038227529416139174960885941829490764332092446120439716695267672096424110704606912793913151887829543223369395252674552969167627772034884129164086510031715942027804860872716475594045174563771756307495207429722150548269845036494927941918050871333010587916849905573529419520319240989925329705208288144836795060456548108441367727901239709507802778754750399340749800112875716121468492627554241462275805305692419302161672915564577844336167299883194776812796315456619401214178135414542999421225433470225372355656999798319427567475772401608486707273073852068384747012623803595772433837063401170739248158855732847294562261984255730789451440263864493703966164324094202829661160222840140067664955155452206276038144969113258686655266871084665082104406285806108505775985542328119787395450562313168954025855416732759419605567720868266098664719181876345487288608187573722537795830116106831173) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q91 (v : Valid allSelected) : AllMasks Hit 10 7 108544 :=
  chunk (z:=1146629575880901018068126435095582834331507295347337069517635820414309165295202279460163806094129946807683425338816405911442445710709555746972420229754141592004666580692199124766543285496186740791294032478863370811449243496534046576746167895710481213944282787493090410991592624705696931373165068003320894978999878348785292492147807786228430457621247984068442752900536438797234407254157482406171593192935733589669159205849648587235789719335994886521529488512989594812757265765626437645356981621488680512526491665727167302707156341860900480324297518908820976825584403756402990447443472816009032601695666213410757362979804599843304799328895402073489540120084811851241947756051714028649921435509884838782649323358514060682975131733099554431755783853082321206015287769585788129034416443232973835174974473897968326843042232329553078812616177624916836409434120812205058213239332769746215614442136894365264763851381425263901432808996159979413108858779708231765094582376665159979184249391240876188919440134208111398255578635238125099316555165309492029826052652584333466466475209363492923387297825255835234685063645984769936635246388724559970740765309489801666393519919896962836670786934015678682510925400459891641495800038657830399145897380378339369553414137245639023439828045881696023414227557443393404205746850300602359098645223777076802598408518176427204545208732692186436) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q92 (v : Valid allSelected) : AllMasks Hit 9 6 109568 :=
  chunk (z:=3090519129584062879430943558598122556300566599152873568754536177238578170683696558539746739776726563791376802943265270205567757035035035728124421831430818672880182435089484608559929639275763246400375781332558434483767561612790918567165038916869691460106142565239274279106428072925225960851431337437152992660578289098492595171823213402117531138770898708251941888658884525413483701687863784301327546616969737867446223732105745379853525756959141352933891566211260219800962148507630251954306470508301343283102649386159939819733974166513601431703334668981493939734182024985530881477422008866594380480395287981382377757425363861736517368801895755260822435844392868897799119119142208357080237687134613440227399498227772848827136467111783032362168024235686863558490039254866554936652853136367014204321382293788172799744077762676051222809358143118187821968324812577436939745957220322160050231139042578854498248580461269314374020921715447929843823316444710704841750) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q93 (v : Valid allSelected) : AllMasks Hit 9 5 110080 :=
  chunk (z:=269612283052278095319949815627722934338208647610166694231544613660654005084354217657065205500534024805763787847607875730817147674425827141101439527949627874978295017923430818849276629353876098615702400198697673269747244113553271331304765981868088349549983417778724939895195543518926827207675968630022322836621852851155733022847380524769756874734494336653155424445973194954889319438666881411505745667383728710341053328123187560792046336937028419224417906131483701003630332678765497841057293300573590867554331043374615137699145335788034728884667188311647646813691890172899490452029764977845371936287792277942253586022247957395386136941996497381162465546552245692855294722663892595979428318169417862184835338279114557227834980162256846308973531825437994444302431702604896272367128678234842246214343451259497600210129001173305661758261901408996948462947033150498600802598099340882542359090318154579522243280350115321872497060901477975237558075759439211112470655156674750619005684902392539843108356651139547319573067661867441324215107196485403299556605502821526573785733917182400639340428662128098380472729986895950610961428064843670729686025385741534034889264693527739328892386872641903152953747018066920217964012219545981466047984427225516878697895236267851509758332815777950649389198972649967650053050208016678223870727016796923124664094243150174878842564426932722918269734876010338304707947845090006287153455473958361500932136611022905) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q94 (v : Valid allSelected) : AllMasks Hit 10 7 110592 :=
  chunk (z:=5049100930643265045996950164333934632658454178714024413617971825731100334430477958582799143151211658218320554901486867966248832089000201793634984770297017615795417073631562149476599979529748624815868368648483499166293565111975394648145851479043623517029752040810597820487973360413264079376085164387692327498177623389448535617231864187030109017005347106771075192979552676195430480768090917826915186372662124517841777476485011085282035993604106560460713643297074509935374469738831865318628967441306469452192125067251679419142345361387447128630273660161824794305185646521966584892734265280189988099392362519886100776405518390115047196330441947755115036723515881234302193660506704209540563482089935707456173872937031849691825895028911986476785901997860900090765799866357779352958365057286959530617841643565106762618259811671594597218240817523222827987961835821884646869854335244577890875883563949753535792782201207927768767549966503771839870085402055123458773634353810308843831176891532017104702877345712853975262142484181861560549633161845713498784172677342323668216872772543620467916008562020072937761301062976578443094516764088720750082564422451207203863449756152247456802710184078910125130593793487301273372992236545329595107422781629556918983586224800790645425862811246606882542926985946147720278455748309725640035057632265909806921002850217931522780433163449468229) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q95 (v : Valid allSelected) : AllMasks Hit 9 6 111616 :=
  chunk (z:=1573128796339175359628094745276219589790532120278628698761650152986812686337892148811728233859068922865931338031483542769482679740178649232251998140430419921517097873698406137109001126259509248178414047625809678024188127554777383365213259092558539929067173972200799988481283888782312564681783410123266209334413681645255492089974119991077611856784714451197946952280760752497477131517142048862004227189407604469790254638318661873017754676070667431574583826683270609685495969681751208598227823927202437294637790641985586671818542975363261503096453627759121724651950621003214060403883133476785611640260753393059115155506376939480508271451852767885527909281573024869133065926506170319255845322962118710002138440383842254083422271893851801599302272733036996645696660632552952885245303134515506392516628804415014529851159226535061215392210900152034442976068378199870788763794559322253294657010626663698680100152856413713474670306565747906168509426082196577911830) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q96 (v : Valid allSelected) : AllMasks Hit 9 5 112128 :=
  chunk (z:=137343360334688931598458679084359884486897665554126726029912940393983608999058619262165157884749559527326687030788912872629434132366547136897297895026928641991093283156332058558816390665027213010505005653369715194162283743312877329516367429493066896015736970816258536912530164025104620723999797835689895739484706055546271228915417836231997161267111998935815779541131263478084710052873264192773355501184439714629726295131015930271313357583506921812196329235486832050967147396452450025313294253028947624297561753223542137775724083449679353301723333476034604626163033561126758349696965487629162945510524751016117090394518303891780644877810103982476957101959185084431409282566934817014324974522707664938242468335222535381258710649518192177361840951035422964766750457333747237736650051496172739543568921433314233806999610226356792333860656535760990302554701895587267419308217934981562412890449901831486021711134913252396875965659961543904483568375816253280342083271732865848455791119522921225666835825381584795930235451833621940322503098879000545236919827817705799162421533694769639874203057831153862972579193794158468735570293457355658194320264571911663481384372835327029208238658884204773182120750324485295897670996464155913501101969226407963506396652295678972134889205230171041000761554458885789724231554565939482402751169025405860651868690926713899201925565810077255799715593813039140280148941181521619118566948762678808180853849262138) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q97 (v : Valid allSelected) : AllMasks Hit 9 6 112640 :=
  chunk (z:=3177720597712356043442519525415088362971262885630045014303789692177703867633580286416101819114770252758710283161363298237947233773632417175371163396937069473939213923542977598234638140982641499567737579777089659826865274764973655784979047761500327942529898478516663193261615184838685502942526921038019629880723697988457647277332894012295434818474112201494491508036139285709955972754114125428957571988606008572549557967963301253923265754076276091441986036611888936244140917981199207713316387521437561100127433861742807322339612685253122623506337232459043759927935488115046233387890702850730769111227227451063472946994803472647983799617373686817545147389466284971269625720540958696274257819718312619608286471449788455116897237079019208823554784340750381411192672438328515271427120731214947575373164092489790494434114124178449244455487759451438519898755277752137057320151306014719464295699817855450682925347305009960212418712937026825440274903635171233760278) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q98 (v : Valid allSelected) : AllMasks Hit 9 5 113152 :=
  chunk (z:=117378239068120941761251080647211981512480711513719682859620481250786043566693643804741546742383219043047681764167543601013540869596584967970212187137323995102509912679653717842053923161628896626124410506061081309095082678658242666479992899221201610453260435668534219112735163698255179491755815255723754251277508407807258868852837661942882008706254561044826443024987876020566286547048220768315130559171203972851946449143965315515245770647796921228226719331524783108692532442773246399562142292780936280153751327287468678286751662879922649650702048447129301962833914037277552474889896728050143295564599848345549463251147839349567798802883530161637830249136506236433684271388960576327339842162951591662621919032225738139659280789330383418921926013790692841781886713103702378963059499497270334161818144304312089955966934132760338610861343045017388609295513118744156562166365660530619346442844318821676692881762621260027599034167579417234811086728309465680459913875555172557705432997002531771862158787731211409257179781541341956309054444765354368919355129462012482315643722207379415751911146454913523454587802317209123258417168059006522250373457526341666128021665732153723144709619573876082424919097895877661368102114190718171873868562933600974578392978128797228020058384250328868757983241698026940511310617481485798752597754236005855417447130803100501479352286547285686792271935591195790768279319977935387787480261836944174754758291884091) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q99 (v : Valid allSelected) : AllMasks Hit 9 5 113664 :=
  chunk (z:=1034108078490541639670692820024691235630527319234614178526675512065688904205072877901946438128603832961683624163897468676659085107170054475931007130986782669208532132111860757089230981303815916695168535211763223075122200509167593798194149630158955721407071290772719329558433475127145442069182329315376548357179611554989851281699696428526474613592387949944493439627722120111586084895451821157322116722028041149529316062398352677651675780299370490204502442316150308879871060498338244916981449857346631668083115544877657203270355581364614639608773991895375568532231983280682671318578490118471018358293685868939551055010420122956738488050797654226725359905791928813947788974151107533260046567044964733075835396031296003578799413640559514325910251206270835172520165769391889837614875386449164071490534245291270963791014564962929790978260527479403227786000490515411902253081718264051644330509373770345192035266003987227492260246926617202229495805807284620168316934102152755994762872895101165818618465348776524857467826616043162148304715592902616787128475708410369931301201596431867504044438373518846812508394028605929195503472531151270823075361762526142355193762293517823968051631969878744028915796447884311706785184342020361676892450205098008399334454146115416344469524036731852993607116476903498229640061762997462326863036965471569849671757590227705850763240531449742089471899861343702744543608815023456719158842441490249137751228389591102) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q100 (v : Valid allSelected) : AllMasks Hit 9 4 114176 :=
  chunk (z:=17862262813896900629387394259711591078506284556766816190867647256674216303389937882127007791806065878563981111092089896219819401398706393115246897877448282198094265822300051477578622488498711843396085480108863376656708151389262371653851763068778104885544813383417665244369887079345343074457750697418314532531163491955239795805193639242378387687826720038598410150340981404013801813660650630819793426772323075464697603268348611638644220297038943959096601955523144564446393689121957566937837445189144865656055487364429925451531215324935237751621389673696317302143801987831717496122821796357561429266304735391853566241872667391166101372195774749729724227284496443504372301064617892746448208437837552233673808145939196000905415834714577882561565935891049919675268382442098770387112436395979416099046379794045135505699249568293934374085973103511583731840375021083224146254131330671245655125634195112401664671594876496263489071129379170858063063045733867723392600921470338002637968623668322919797029495435616803569084693368277068103717000221424593044259114702268386211298720609174179305267388685554394859934977709257083942397583346007479062274851111074428254684672860152258959669408203540987591103674482421879653058421199753583151634970736069862162057027116344420618061559954417564745600377052334274827882015042157568179345226546109195152355452655489940835340225625040083580914675045100610944307099745662569346362248370872239994175856111127122) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q101 (v : Valid allSelected) : AllMasks Hit 10 8 114688 :=
  chunk (z:=10534615738904851446763772769471558485835921422004600757879856854456654075524491317502772669678623540779320902751809530682285831945305414025575926860717505621972653217418770612231505186496164785844099114009952298754659875243675858910984466776085537280609831891112805963347084600292845892454827039915651437696280134490943857814044353544528450705743812537751230476270770812883903335734035503703737721171363815042414572592203221548527210479598524104496564505988170653972265232094731130322980804518738092577128772) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q102 (v : Valid allSelected) : AllMasks Hit 10 7 115712 :=
  chunk (z:=1320280293714551418715657475076836359917216951491288169429796963327385329451021683835697660814817358405951515955338891559577658962231451350186740661118716386121080602809217577870890649350132092243419643817143500941784395611688134768681070281088216685302940261782811805488609852354026319385168990683630734669072025412246550362474980249756005310685817952400853438557528536962841871915535493107952798372169976098383262763311652012995405377358903521673335137713967600808373999669488612530704457900432971190514176827278994554366846966061257475897982225833327801917625996250619595309384352237209152033591655472514928751956648977589116015612846156850217173337045327232679327710913241761504305562147545327424439060798922614095668647550920013327473753763747476863022591645053940565546884841667506432362138488741908233068068296986623433359974084420598388872251810407083710703057021004567233348779407495853510521208546226988868653499911576072867432959321759859463809157557841213891015098487706122262443521031411073053288833071815457586167841699290542296902084003016016190811211453670120578324487103803934301005439566201796417963719024884858420487484439895408588106192317816338902534690370301274725462164897609384891947202118652720880477992549837965842817082737575620403847673325258264499348123707080266054448632810573976145334262515691877139731386529933085348579388003857663299) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q103 (v : Valid allSelected) : AllMasks Hit 10 7 116736 :=
  chunk (z:=2293259904987334082933253806814392301964703265158494651182468521814404100455667553614806383454405350478049291467174972356271946701164412602275351570736378625993874664177387837485379903717601694306722142978260999334176952195588656641114040907127996118876963169548482927167315047843261743028909359137849623282057588518689601000957505272428895236276628640746071115105465707649635475808715723421155815070189116573800669108946710545634599576985017121151178089430353025725650070050103715539384966072549120626586971812318325855061573275328141448547254161025320102318126474889135337175767494560231993658994823992182317411996839705506102368835633881171018083633597551171223393573809316183212035049392553128762194200656791722598993506010719477778061898472214038999049289049766989708407037886869503588240662444870755450147681038793910401121353795915584789032340468318186704967387882807111857804248898540333624325839910961332027457862531555614813956345893282434218285321201551203703886683129323408673397413089100200374455170842179026400211584201831701605691447673226054014196469869365463724603948429415215743031809507172564432560219373378188505678637939856618091346697803038066802300052703078602773261641654653822505896115667571154322900166095152496272622632430925400215725838612704150803495730849705182186788443894201360770452307333672395685467389711141003614607262838907929926) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q104 (v : Valid allSelected) : AllMasks Hit 9 6 117760 :=
  chunk (z:=13288032508804601855969726684370987183595152886107578651150840980479302223363040801868578887594265798605013591703246628136056283080974358929951673032503713812639849637881341296766474965254033145204560494557305947905668208445427988126854807010300882213061650457910621150728329089892287148522265038847759535986322401028996683089778184783231586787850605268961388477638950062631190374671975641827752553686760435168834185969215622886982710411740103781549195601561742544997861013147706870223633429369563203527318331943434961669715222563788980021456730253950077614616568399217164164112826586554236223234255971248621192602794872945263172989316459863852002896018963216970587803299286387379886796556722053446042928780393528312219278378984254957744488399306648343148432985807947097231200590194686540299618348998174533373326893538564713925733957353612184636027733349192499120252112906959048162436664020063640240199925781543412811725459213852789568663741374366570120214) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q105 (v : Valid allSelected) : AllMasks Hit 9 5 118272 :=
  chunk (z:=284758101386829719032245835710304722720821651194334427495208165502644174818601840537399318249166032854554052395745546137216729497590382645918788084197882147848499822229394020601229344088607985893983706427059633985073364556865311176823623324727119196019413530077001834955242203951275627940507898220901295883741606070265666155848889624658346182850088313176732663165591466046730845640834214117013343694228564276964043765218526081486064439241171791986723152917998892508020641186380051990379320628325731703603767371663983858482033755563584055218938192351167317341865691029753838464905366884771820002444103857443969324351199822516721506871857376771070957074690911782978621332608766980033344615853245773319848971527419930484775497019815523540263901549907331124995043169106546085017505642086462277169732980663892811123826562474869493330349895413357711675944942418266293588958870557671858817688197454276676452698175174849550256336057582145881430637875328082418468975709348473635361544837786168037408010991153072466575359845472375041026819526366903129914596250633328834230959727970316317791537471611009773623798562068545581874666659216276364874040740919586151000513176808286748985166191267470727435801527765725364155984591701521119762452692591155546787739677093474123694731359869406667652724306909228889700595502779122555124835107207866476206594152187212985318013283653145699937105370295526736183217806749350927856059905211028201980438850046010) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q106 (v : Valid allSelected) : AllMasks Hit 10 7 118784 :=
  chunk (z:=5417587450468459630895994845134755195193620801888412948180784925971997529932665147154939958097917802130366024414465943161333612835171688879133712658293122266039282441872795780542501637351643156048642613281610464251752139368516453791902245866054537410447305496998586976860993982049816639996279841529003594756963791323067873657092766225379777012355480450114417988675731478584910342838898352914796977828768009395313170931518166740331664509839257786872065280006205680367553048812432432949268013138383626581005739081161955897895080510641880759801647243396662563679315474219055846408129481399702243764626885158367828684535461285880300403350958594617012956280058206333945869695836965936473625141842371123074019090941227607089467031869265162885628005516526790972550979678028567188203618560880998973133204315710094160030183023832424374175063178086217867080057435371543900837634060519044858455631209928065287306338288934322012049897132289073822718212122794690811986779599275615974423057937226414732366182100420042092873409811868696569378673267452199185888950429455470995792267998586615800638909933686727800860103964800668504326692527834831649853155904639301768302222682855496387011481339439335765194540773113615455575152194763147316435867300002382339358801225833741947841978049998359612374830567533279126074598000461383912624517325896656450468986815238277091071239191634380103) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q107 (v : Valid allSelected) : AllMasks Hit 9 6 119808 :=
  chunk (z:=844773768657038673878160172249177270376807668452150804581739537744779153765541311434509335165769488027436839929381972102926529236260702255069022844658262575713115740188152728844961855512082797663051450370701711559160916180423772216656086151832994866552600083140068128789732710759308339525349902758848460236453744185435796715758933177445516913708006022158127552716310528323575448739097893940283995559787119917880936608367382571641679025578943834207396497172094020197326107969501148410982993341465019169312130925268279313447559603908390878589181327507664354103287033189536585482937977645496666753347376319633445739746262058994419229845992890369628285756119251038162227780447665898717775238704572579578241262404326639063007258889039094714721746553125251551249074279296040279021862411330224267679794375605056596086976124654081189301124605208523336693914697454683212723607012593502898509012035728503725266947309074721323806181564371671403697955657374345331733) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q108 (v : Valid allSelected) : AllMasks Hit 9 5 120320 :=
  chunk (z:=294438365352586694982284805006081639579404844992760634670267782420268404732805389265687204754234263239491089054849867387883901204964704012830106704195452130091121576285714196766185112924107599298896292808416414798506423596910151363535199863144666780353970975927261053628968697752834523185311552609264156324338356234048402679077291531526534985626855538611898305165178851861541331683969367747395925479950887402584179554568027773680804313503011949370491065404683839850023380576772399724780144483277515675622535900759796964745866686999734272584119854450480459678520876236141538991878709303296625919040793562645743960914298019084996809936897888520215872202760845894660547476506969775648198470523703395913228520280546054862591964161345971958152588007793908118568980101198957047869242538363383554336342895175691000644461011010777766751619537382103376447827541412105344373743900056417058204294765613858144496286751551191697404543552855131973643656831606758711376547138451792006656473199657340266695334853091592567944941662750032484720415763325808814366028578760428755709287657653921012308290926434529898371850869187626851808849923568827736596738590414871111071665837017149730242138144199792775813072727884757054397598811879636562634040271210349175709588351786720573356643066648175877792935282602509520963393168032614197996654109869009881732314020457235398580806620910716419125672802032541367718062369091556401415270550607038795289477614667836) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q109 (v : Valid allSelected) : AllMasks Hit 9 6 120832 :=
  chunk (z:=106299141026781055003692773896699325018734091029072722808733664688298456421732984825724120964081185312174363543558445306708899908707575657221158042299801945526778540699966444424127245685390734197791102077864210030573352140187335613609424876138896183004133445968562550390130007530670456229756859605925163915230547424406206249320437826226145389876972995405959731012657031582763545184203868421341197306003538786573929255524457047465812886792511177435476810409056392243877390760240698954551385066782825836430053420255573849394856775207055552410896388887237989110274259732324968985271332725185869800796623537600200379609319911269979784418313380817702095616224796877784661963113344913162184419719699785034718854388197202980323714312665703437330521371914520483850534793139449173890628455887774656588606250630083133796327630251389665138489865610090680636378234880433974281534836907523346632636204964302642017416973473984719810818809484499632716664036237250266133) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q110 (v : Valid allSelected) : AllMasks Hit 9 5 121344 :=
  chunk (z:=9509460458211109267602144694082518594853179476369208292629361274692850584250302838466602574962182872235861576415685170566695991842192123111040447480737959683994271938749248629794432539999109693232136196414472689187098239506291307701326854472674074487124601689775034904380842355408708518666716444770712502931718085740875892708000416632050474934562748796682288094521891728003770441345241384998228528925396716815951214290441976062561554106769724513269276137429574171179522523758331949684777577875820943177295705748257239769000220301167143003683318653460468140936521096704272514085861232243956961934021678436888271407906744977173173715109659173544510343128634266961496647274612316676930020400196302010006217440643954776021511481066334458117782698360530006052308896481339652888193146238344877233742241919768297077904310763997657318454329068588658480009228432341632888891833247379256697939494038666683503362833356394369531021980020521523707014612642949932506976560295802617483496060216741089691495999141119217992201856002919101876341577916266256995873500927140772569752474602627020347264524246927197836116040881538066555622515400031050109733374429275861849629610068370212693107736246033438050510375550623767217690095998875786984781770986681724431222147234295680088008457192086360995452934628260421151873190206999538869301339976809087645730902170328948710785162989887653276235372973036169263410708944256481947285009896223506599682087070730300) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q111 (v : Valid allSelected) : AllMasks Hit 9 5 121856 :=
  chunk (z:=1034108393573961459601365407850887864944654203433673084538981845638391113548611023672391778771990939905979780364537776915360745331941934607610109369227138821427613280591310745579037243216474821970834910685913382447257594954779026543558579790667289375688355085275381546227244297226614887900258440918123967954170724794613378413486647149795636051290074834937776050034415519439741900424151132981754609510913068096761249139546264748431084430995412958250102679439466517940492788803600788096550363934349561191082797443539852355036615265572539499023066035958995523235883063234331379285003958726692621697255230965772582347631104257814190422824939338196622013789862363625727083478820770152038430296069795680641035941720225740086918306935446287103452405701431533119500580768336417232143126573759383834520485341638112288675120391195889017999399914302976117937831783775216965437688008260133877744852645403937251774390174263324607482130330799509321448482220121587602889553927891615725784602523333741289999988015649862209293891146365788381328556267482025350581631213820959598658296490559951699333032884097971048948357341627032391376317033905231255609524322621419377608820202241874119304283963538444750868116165869763585062408569077742638014851844522053766466071592550224114079101034702444573953747761573468852446969099771692972566623190411622611086806743314941821869568012325804617442387621238188083889945573025737734332229997551092378756927162419261) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q112 (v : Valid allSelected) : AllMasks Hit 9 4 122368 :=
  chunk (z:=1198207299532666827308661461252517697524713602608434384498160631170937387453881600221953625802520726988342483170431348491426879799759095502828571093168721323046174951055107058194534282488784275998511352472973753514990399924062236711927797940458575517383587809409849150171155807389908324454437144441453494848429878927055861955188995532781565173361353056705116294799249905248007415964945484246115495848983093300585995570602703948220692876409223390802546739846925523131991192324896583466408805029438703616833644431162867579810301389538948308933225135900393278238749055940987170894876938292603112437828632331783347266810239951427964684066352702170400288455683614855065457563969971634182360858444925241986994264935445633621302108801507223442043373526538400337068662686628406944669196917142053514172104282614101729491768046041639184250886335235166136491103831672057859762320188619913744510903816314348360531642605443718832497757725293902390651055821970489689496923791537306819957540690725315003601384307887506641903655352673423262384849641232223342845326633609629608217338626581558753645599953619849366199852315736507620230632856076861294428613929035891038465155971827937190943938138269109976834502186751446347233122796399830620138559423006204552510155036089884969928291814118492816986492038926374592943232615081887729163752872959047855514736932652991594101701698440120125993434823227522903765176192842640577826235975294885609006897876175440) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q113 (v : Valid allSelected) : AllMasks Hit 10 7 122880 :=
  chunk (z:=5600020869850518651807338060705106430269868358684219209757796507469337920407306314066728733709422641829744154008866654156306728423821625643998342419835651069202086762558442716199888818900582948463262848008762996521698825333980964408956890524656425592942266509116928149106546146777220917027680062309155285523278102190992825683985321132213601128055502299801309803796747323822690230498129895429682315760806678482317812756082787920159376601431701102010495143679904044180945683937323000083303517568823889740670185537579704993157643418196938152614495589699915134171489118305315397037617672070494427540676450979119271577566921822517426651540456019214228103097476376023458996376710017181967728043779567832379222374672932913466898048027156586284410745478928890600757052022799324862362988460294167871270592491291379760345986279579985944058161343426393088895078658151949154832811286016375612777682611523306881641622352995324164584169243833924218862710445283229616607794369120849296055380968851495714757719623297259700009899923932118303533991406272280996818643766518636322155056495069430469005554072761892856513191659637366738621075858432053367587730141933318438959323640678328145786108198125572734702305959292447309360840508045911163417390855372831800527872800450224357885537186607870197676235961206270465265079111726802856104862471299716886204096832291903799943285500693906756) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q114 (v : Valid allSelected) : AllMasks Hit 9 6 123904 :=
  chunk (z:=1747307301784337752964525584610775963358026520712105915143039976730535667546488620569987670025851122923666133523939158121966573864793729671313788054380223381064430971961808508308301138181449781749910357512441542133204012657759395552315274024574522618823151175987310639786800618398765979476652840323197361139184115579365592801828591093417279322334203205301774001277219322121626514420031319728363128144360925037041978135481724409804009691788075308259250567283840673930797589078437959706679459892897199846505054649969718888812768092586633683961136228189866466552920679187211651299599222855526223217234861042315017186046385589952134880444318585989660847947838357903353853700851282976753455610843155162648903283625908563280465790428603018517114792477834199981674713248805278302526774977066819152811734815929081950383649074492223662893400946767779808443556317635675911019944214670941195471684042278049754133098423551341607272649689368973843496281827245253329944) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q115 (v : Valid allSelected) : AllMasks Hit 9 5 124416 :=
  chunk (z:=17797391094611400531669671369565788750261598014429903149538876920887780629037481006292610859090864966032900327917787248764097530911424742909068406575985652386663321942218155805713930694795297157944146744127367926148794497561857331576400147706377507869430252257440183449313373549875943454157884268476078274830896965812168052548531235824715860435759635536168741965237543937249841519763496934806029285845017498540069609284276432971058732953360723379070581771602571624233477751536963327531361375717471661448461224688832439625264542703321386777848311467534660076103956343150052036198695583868282285341376825519107183418274637974909574165819006026662163944858123969898111055144700756331134222014204002649130554575472721078395111522396951202953027289283401878166180719621733367519789981618208203736175616460141998150690108169632780123645266740431665580926561834261533512852069274628875770201026164445003263410897267769382119734546930412692961702113902823257252933069722037412136464573686334959978830688282662715265981886531034508948030658812644106309842793849477357802412176793540798333185302585112905144806977595742887435066267318244480334027173702619540566585676871074872239692848885742396300938883593737292655551165723239966204069852350990439465912860120628697141261596017102172524562228452320787142092142357228782245019027684234739031026031189296488382214648908318947105309009608109682359110760990472461467066960986424565540978361567289) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q116 (v : Valid allSelected) : AllMasks Hit 9 6 124928 :=
  chunk (z:=7047212951396878783110784741822348386938540325317470524361416442270677070839456723789376542742524334510476339055525471683043795509739271283346945684605228629592246644396443329995827335909292316402812379319422274974350393103602733932967899143201021991534199309722904860211294364659915559286318876394229731807312837915898552169255011701253718300581725975691722635361640606638398791814630397175808531398878737801808827263397165069098894867706732396034657975898379042188044434931714507291710372570516170019386617367880074149683295165032421109764540920634440391937582532947040102044529594391635047152962783080888846272830868272318757308638447078462297888848288480270693507218581134997020957434707645422640528848944513921060457520519646664329133757708249740278749489907853094373622295239543222136526509442589482692062522573055528705496593824857361117709250820444582839749292067593579362105275831288139874698931433703341038180873613715391794683753091522029487126) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q117 (v : Valid allSelected) : AllMasks Hit 9 5 125440 :=
  chunk (z:=307202450221814734852514763331626663785813496042763351208126187071879869872481322940852952354207143332768215059099106352436962899389399555734487862049555566836338463552053601074809043085215636058411321654526615266604062851997084019220868688093263387319798474254726459813635427603573558379718719959077876094193794711584084810628429827379151426896668530528777854836376073680687469049820574266105365205739898265519482609200580473853540158565460431532469537835503726125807354841269234760964212803181841305878628660209854947343061765396187015791843717564106310685385236004574892345877719504185529391359711168779309991552097035234991089952172101050694122851749132392445203083004673885593384439462117903372216260531932658404677449385686728712216088147914655067168483582167641827163409341474444795896696605265296090954346684941265205134471853480358296416398869641005533568514598454658701132041995672278038046845515104564228340327216864848540153333817152575337594744869971411497126663064178324656676536334241125364052954783610353935899647526139646036480830682017373285294107193374026068486682706982586213349916505593330247902666256038291415175091802808394255454345916049908927345072967322535859708589071495596132258230393310462956767538728323819737327169792196038171733965312640486596650399231253613158354366446965208900793947433004714613814129344099879666641238044378993101796563307786118397616004570803823444946131328144690397364340292061244) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q118 (v : Valid allSelected) : AllMasks Hit 9 5 125952 :=
  chunk (z:=616825194533383335373541533556065893320899608073551469003271579287212115153890130935464285962899032626717885855472879942606361859619126295349861333241936566033650899492525534447813865563502106066161987461648557153747083797765998390461201226228415739803507681041816852197697359668152729102081499335218191534438791635205780014713711394197955479124731847848996767927485320649410442141279827853060372819750569482379001030414917246576208714481052646367855890780223799280293438891093029943755055490297172748321918623506152049346060482167300702736800168793494514798064422712796496171712237127974602713317956589790026622728558916970901759148281191399418246983451402869303946888765247181436920353153238224403452067963098781907340060959052600341276917043898817308605476180551220847493816554765631025468989950921049443766067548678553915090464511715975125988661889245639972770532022148383861040458854600907090456568865227379848807858141550088237588104083612197202006055650134436792450744459816516152902351705840706630358094326785796801337558701310348806791695767312859542099624720280563837308100876830997936376867977153235180086497548840543256522132320181809543397445716006776654903959071127669490675142516141401408136270396378491959727481031903243227031879562250944369966772861875227214901275231998625122686805083514571263744454697904840947356597393953209880155726165037632315085581428893160511018690085373694218733325133341609020461897803958331) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q119 (v : Valid allSelected) : AllMasks Hit 9 4 126464 :=
  chunk (z:=9830493054297721681694948030340296260910845565547218469793209357152209291623195464849301609278996930598634065785108661801751393731414577827352807799530157422976959836220009017807111969730145690089476105764232376706819425892708909283778820638737099326744730955657231620069092064260135350550994976769018273493865277200096270766454850314842996182988448198518141722931536241019988688835586684836405612022154389175154592828971902210420282674874850878227948361180856748114938952852797942518485873558451420282745522252754086614591446302856156235088000509758076984677506075544049766892565752995342776011178506174826395901234912706687018128065957937043915400494946077625469758278412376684563563501780728589877012327312055419176866526751988727693881197316113803164113870600836211359214268651958516667294272743676734545622639119394801956638473033585616713594204466812641449565780207519140443809950749811749665353478928323963037732357630930771302898026208901172771597448924991685880396980319750322320883685022967118336478664773620671418088790842369844258355768897762433257937395754006555984080556455082391548262064915162460798526382228068105304590900870892025420925983336643225835285390291448444325913979163133169539417580737100210879989162508192566402165046617753389900176501000014816331940008587489171549425070485760169481089051806198472981118141835621397884350023151287904995085459998853298612148561834584731180059970535376567728788789805451857) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q120 (v : Valid allSelected) : AllMasks Hit 9 6 126976 :=
  chunk (z:=6960962279168101542895009801063461209741185940036795932653594484665208323975985312642698876007741640134477015770082807847171003123356060534367573912312558418925672780614698178831096086389319776658851773413979192968710954969417462698085470338064347169158933468160668925916985433486793128884902125269088798214177559118880500859885673557445908775882549600866966697059672921100761043700380318440734705405135852651494641809579980473955554760420696734741536947107161777231286177121768066773416824646340943616034992170751882801059427270979889038547419540313973180451157488839000989323874244256068211092083733070264666810625254796152951267623886063089030577573487305180179229732217946178359087026831330935111553835034039273135259836937898065436162108886874905859275013444184464371328822795284736724792883685390529379937469369976401522081662053711685775558407633184800164280120603425873406421101306388524554300125133487444007555894188974392028900233431940486267926) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q121 (v : Valid allSelected) : AllMasks Hit 9 5 127488 :=
  chunk (z:=4985818453495401268805310981532051479502986396297260099062181564956073837239303765304676613322610878312347165201887622414502865293185067947817143471472754513825800227713752241589667739365897276192488910289490437480803143835095164773060800989680576047732158362064391831438450756681501345655940014313437683258485829828745386668355722083080282592577813301985893146019470128158964486868786770533072823217767864106212694809283667785764224827509079333901915449707526801568224124004149864827816060109328762649456949860186103630562716589461016669250364870592793960627268060452865708500275660236733825127606451294595463954959258277099718677303133530534797360815701183804144356637505966666458399262522063261013221857205350307018820176086514339031461431199198119749061457463342191055433288392015011862086321266981150832677832552368432196492131160228818220893483727426379718035844934321824506766714581478314407925371375053961429494383440209219306628124455638593800839717022522505258629045587188525233589688093352940463694390094230228456699890458108138930615686655429056744891484455374574262794896351426000202069579167531854423279591688607896892702230405585705507169855256890575333694030777676156336983410233507060412124759150229428460793609294010935038943942332111814322837629109396823196182370300142114626866216134122853582625816467804589704043199197726207731237840599514569587356106073866113863577873975670631184103432901936846863741884723693630) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q122 (v : Valid allSelected) : AllMasks Hit 9 5 128000 :=
  chunk (z:=2506648235392895305851760857622005721148472413061942626912464424465577304584203063393007397420126920016020291387431371205486966928886129195270199616957987806940971395696296361758991147675703819408301137596051799220738491813831788899841021888436905235018752291446377423476680726750147801440912210756653938580575491049151177409554038444720435710014520795042573425989334295990668456480046325675386379643209090174588090761035224396086784331609719569160792581012787856162304799087684892194026997155242184322383139245246080726058882461090571421903025821766327887564287036601232219490024040074614222096525044980761777599944222301515548926234858026652895563843231402842717853557086960217183597660668124781722780707681043198774188955496810117494489512801548236811539616301779212130535784712515923799505199287302452015547486964080880576154772966877672923350817566613245338108514559909802055467676945244093797554606317277608357074651744371515371289548634135623010801316026778273067434720156297493890025507867268873800165428496743711826391516110724237985786951917915037459842086983724943255682438366551234219239693090038231262674825286951513479026994440628187391283756938999531593643396830137253759067261770537652099397644669202622783326445704023381280118391945015606890618799572783863945948965948135116043567527723919729066508174390153316376560330453266378259411230733431977944515040799204266375327793584914489052181917193990799947104339517835325) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q123 (v : Valid allSelected) : AllMasks Hit 9 4 128512 :=
  chunk (z:=7512163767659497177714782706595489505258915692878409656017133853034430462354752881054969761154841938784143108787166232417108316884154469566539629984454030548794987852760828182679179568634502408474315785763951486033381963065492734519981160803804664533990729777262179639809288164526329502444999834741535916499370107055427596264428133580073880781849563072957478077634738889138200433755385541529167920908344763599291106118558860905307719546227766511377773854576390699298004556460357242554309809137076595535593722971235908185842271014174287942673391958031776827591304327045893802652748247098034038028141904382767105836293087109559052091326254180538294350387015743034229356075325822372002341009918610771087948882451679391515632278623704405860136545392524702959284905073494675790761248149405637242994282342034374848388381928684278940401666510090552846672882557189891042369260731207244733272862151410924013251837694733360094405736200745650918246335381326377254187887622312320240266746108767232784972528603308202658152388508428179513397791785162685548420507317376105165825597825887365401141445711768624271559294793832907255754883706272459107415145478756977229708589294418509199800177854171502924430769277957981478829458074581603994084500266881393072333079963044554719756804010274317375926383218911080573407669617400253091099483913437796337835099034738381649260179341952048864854905551087438554982174578461949020709067511413765885831946673719891) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q124 (v : Valid allSelected) : AllMasks Hit 9 5 129024 :=
  chunk (z:=2447943923662521928310535335660929667261252697288406800398814662855415259309953191700880408706515354719187620723557163053842277582677039173943717110595612464273969001012003695265790315866408895704770468875243292843801330743299213132862739412896249303915633936996422820949576316461459363803342994723793655467263232675902039628931260645538486512312517398207860356550579204505890784812223246886644883938086417697636789649836768047066125553513834328858816491482824760803956492255462526739048923581585070975824787282474541618903055479107731920480801339416699020495015333890459898120450348815329274184748188910283666939820153218094726657630345049557558692366871246551470255644641649008528031771779998381790678940345558456622676755142607609944990388181446815126197046821245443572339069668748520170081292538465560140524505825575027882019230401697994819033754632463549890110336208199442030058802807489245107859230271777739168658239151321366835144555720301087041011030878450186648435999190006637245572708373415404023445525184867491987120289810972195075161462583917438431316792790725419648281935247842920329348804761996550049558798761620597460509193198602244803815295554259463602491670453477863992633517070376858301962003534664344717650963129144795391937590360982939847061772731398959227486069696919540149502428854080802380180696460240583012500453808185586010738292655996126839748559093591447430794015035195288924260647052900378470056846550632508) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q125 (v : Valid allSelected) : AllMasks Hit 9 4 129536 :=
  chunk (z:=2457624461963021943908505895310098088519310026826203155681907556079740769652957824597985360311329299035157692067627786112984793009406692358004380837381582664627767007785001852187086648546805610629277205357296412337731571959613701808463189727696648280244041427365795867491498314374035301875926997398639868273868483866880817630761185050788677932210342876382748324859030835227292792929937368049063427732416929707409661931758273072085060447528146482724498332376159629099301189110037873095702391914773178318417031975869095226648685244644310978956266074268011542989496964320149036564446353624006084124337719773842468606245216969456859713050003288801272064444610285062442403317136484759597983092043237619407181585484253954498749993553881279424006644399481001578393504728888884112967345700796734497302872455813205717457633844556352711589393259495963964085955645875783214166924452888428190146483553441431924540338822260585244508435595528455695141925394675329098644461226928398017769051551196778577326489273311878984506349196660934064630278761819299593851964502277537429214463087588575127289652684777245294534570245177927984295854233967210723854448968406650374817757452416934065981308833913569095959615980839982429393982586490766952210337927267432859519553117613663748029684604631680850833063729790977003037979579719561004761612230366543032413207739608208713219788784383915684603099380977112419843028792289953670012471327333383957816668827159119) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q126 (v : Valid allSelected) : AllMasks Hit 9 4 130048 :=
  chunk (z:=3816039150124824526166651560442332503631395264205779720720741274751920949356910644436521539162899477529248410057146980312897107738261668656478238314439057324948397535793294565787814824155253737932722932287538155992780271953652491702686014897542675741464145099909332394749475255686074895397996227269969817409540186388998896281871028312924761755292983384223624601299465457705601040789458848177673576361972338432588859237630764021160893440864182930280487768244902362203146805912385804564771093579039977588219966597350552932542954964792651615185280410130379781532480644831605995592340297293501649129482769375278136614756344677401013444433482146909317230956283951116862700317575022730211325367081885504170585514598523916888104332892530661285581233038050221263732643679000149311797280234566864555032937912429302531367376120346046750691786094764023323018064279608439152655660207515399721946692605713864404051831182258392776311711335542806433442869598169203820917803626401168791657427997700613610773162069508848530555150486204596581192736606371873100761255178279025400740980069444711948665193582521987041946873573844724388640822526532399435712127656128369151672272329294984217996180744740575852969115576096529094704610585011797935397693892865704102989092274635984323485213163672040449669160884077869219760949016054060279851226083599548455123605718856553440256076139434715083977135851740282683025640814005564293536358379733859255931286277130833) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem Q127 (v : Valid allSelected) : AllMasks Hit 9 3 130560 :=
  chunk (z:=459611034190868818234599237301806274941400912798122541037441377897223213396667937281755999743958516943702161290124235913175658756113455827006484077640515026631712722580133204203320654414072997234684176174081463678094594182712066179198734433635879139207341999814119653313164965973098055924580446606515568841723667922820392827374662690323664689531884790653995810940132033117346095773552747325103133467982186814555347376082922326786781617062622593564281039418000837762094460725795815437304053083080223668621083225091342808374815098325203799335455689082928491581948832651087212798032183403011913179078600628811304524178488496583416750895047968545751304659016973798518858845521318851477005110368246603524894397694990757530847894870613860028018724716031319537984783220330846875522894712731004579977987058416930873737312624924940613812998610924608505902334727409698147544813820987264708559161684405594363356532994901564588932202809511087685804144038752924207163) v (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem allHits (v : Valid allSelected) : AllMasks Hit 17 11 0 :=
  (split_masks (split_masks (split_masks (split_masks (Q0 v)
 (split_masks (Q1 v)
 (split_masks (Q2 v)
 (split_masks (Q3 v)
 (Q4 v)))))
 (split_masks (split_masks (Q5 v)
 (split_masks (Q6 v)
 (split_masks (Q7 v)
 (Q8 v))))
 (split_masks (split_masks (Q9 v)
 (split_masks (Q10 v)
 (Q11 v)))
 (split_masks (split_masks (Q12 v)
 (Q13 v))
 (split_masks (Q14 v)
 (split_masks (Q15 v)
 (Q16 v)))))))
 (split_masks (split_masks (split_masks (Q17 v)
 (split_masks (Q18 v)
 (split_masks (Q19 v)
 (Q20 v))))
 (split_masks (split_masks (Q21 v)
 (split_masks (Q22 v)
 (Q23 v)))
 (split_masks (split_masks (Q24 v)
 (Q25 v))
 (split_masks (Q26 v)
 (split_masks (Q27 v)
 (Q28 v))))))
 (split_masks (split_masks (split_masks (Q29 v)
 (split_masks (Q30 v)
 (Q31 v)))
 (split_masks (split_masks (Q32 v)
 (Q33 v))
 (split_masks (Q34 v)
 (split_masks (Q35 v)
 (Q36 v)))))
 (split_masks (split_masks (split_masks (Q37 v)
 (Q38 v))
 (split_masks (Q39 v)
 (split_masks (Q40 v)
 (Q41 v))))
 (split_masks (split_masks (Q42 v)
 (split_masks (Q43 v)
 (Q44 v)))
 (split_masks (split_masks (Q45 v)
 (Q46 v))
 (split_masks (Q47 v)
 (Q48 v))))))))
 (split_masks (split_masks (split_masks (split_masks (Q49 v)
 (split_masks (Q50 v)
 (split_masks (Q51 v)
 (Q52 v))))
 (split_masks (split_masks (Q53 v)
 (split_masks (Q54 v)
 (Q55 v)))
 (split_masks (split_masks (Q56 v)
 (Q57 v))
 (split_masks (Q58 v)
 (split_masks (Q59 v)
 (Q60 v))))))
 (split_masks (split_masks (split_masks (Q61 v)
 (split_masks (Q62 v)
 (Q63 v)))
 (split_masks (split_masks (Q64 v)
 (Q65 v))
 (split_masks (Q66 v)
 (split_masks (Q67 v)
 (Q68 v)))))
 (split_masks (split_masks (split_masks (Q69 v)
 (Q70 v))
 (split_masks (Q71 v)
 (split_masks (Q72 v)
 (Q73 v))))
 (split_masks (split_masks (Q74 v)
 (split_masks (Q75 v)
 (Q76 v)))
 (split_masks (split_masks (Q77 v)
 (Q78 v))
 (split_masks (Q79 v)
 (Q80 v)))))))
 (split_masks (split_masks (split_masks (split_masks (Q81 v)
 (split_masks (Q82 v)
 (Q83 v)))
 (split_masks (split_masks (Q84 v)
 (Q85 v))
 (split_masks (Q86 v)
 (split_masks (Q87 v)
 (Q88 v)))))
 (split_masks (split_masks (split_masks (Q89 v)
 (Q90 v))
 (split_masks (Q91 v)
 (split_masks (Q92 v)
 (Q93 v))))
 (split_masks (split_masks (Q94 v)
 (split_masks (Q95 v)
 (Q96 v)))
 (split_masks (split_masks (Q97 v)
 (Q98 v))
 (split_masks (Q99 v)
 (Q100 v))))))
 (split_masks (split_masks (split_masks (split_masks (Q101 v)
 (Q102 v))
 (split_masks (Q103 v)
 (split_masks (Q104 v)
 (Q105 v))))
 (split_masks (split_masks (Q106 v)
 (split_masks (Q107 v)
 (Q108 v)))
 (split_masks (split_masks (Q109 v)
 (Q110 v))
 (split_masks (Q111 v)
 (Q112 v)))))
 (split_masks (split_masks (split_masks (Q113 v)
 (split_masks (Q114 v)
 (Q115 v)))
 (split_masks (split_masks (Q116 v)
 (Q117 v))
 (split_masks (Q118 v)
 (Q119 v))))
 (split_masks (split_masks (split_masks (Q120 v)
 (Q121 v))
 (split_masks (Q122 v)
 (Q123 v)))
 (split_masks (split_masks (Q124 v)
 (Q125 v))
 (split_masks (Q126 v)
 (Q127 v)))))))))

theorem larger (p : Seeds 12454041600) : Seeds 24908083200 := by
  intro D l h a b z A B C E x y
  obtain ⟨w,r,u,t,hw,hr,hu,ht,e,f⟩ := p D l h a b z A B C E x y
  have q : 12454041600 ∣ 24908083200 := by decide
  exact ⟨w,r,u,t,⟨hw.1,dvd_trans hw.2 q⟩,⟨hr.1,dvd_trans hr.2 q⟩,
    ⟨hu.1,dvd_trans hu.2 q⟩,⟨ht.1,dvd_trans ht.2 q⟩,e,f⟩

theorem result (p : Seeds 12454041600) :
    ∀ A : Finset (Fin 17), A.card = 11 → ∃ s ∈ A, ∀ R B : ℕ,
      50284999 ≤ R → R ≤ 50320000 → 1497*R ≤ 200*B → 200*B ≤ 1703*R →
      ∃ c : Fin 17 → ℕ, (∀ i ∈ A.erase s, 0 < c i ∧ c i ∣ 24908083200) ∧
        (∑ i ∈ A.erase s, c i) = R ∧ (∑ i ∈ A.erase s, i.val * c i) = B :=
  finish (allHits (chosen (larger p)))

end SunDrop

theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2_H2_R2.H2 := SunDrop.result
