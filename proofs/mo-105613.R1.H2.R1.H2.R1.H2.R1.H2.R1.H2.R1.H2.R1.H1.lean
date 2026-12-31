import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.GroupTheory.Perm.Option
import Mathlib.LinearAlgebra.Matrix.SchurComplement
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
abbrev Rel (V : Type) := V → V → Prop
def bit (p : Prop) : ℕ := if p then 1 else 0
def inc (A : Rel V) (x : V) := ∑ y, bit (A y x)
def edges (A : Rel V) := ∑ x, inc A x
abbrev Rest (a : V) := {v : V // v ≠ a}
def cardRel (A : Rel V) (a : V) : Rel (Rest a) := fun x y => A x y
def Iso (A : Rel V) (B : Rel W) := ∃ e : V ≃ W, ∀ x y, A x y ↔ B (e x) (e y)
noncomputable def ins (a : V) : Option (Rest a) ≃ V :=
  ((Equiv.optionSubtype a).symm (Equiv.refl _)).val
omit [Fintype V] in
@[simp] theorem ins_none (a : V) : ins a none = a := rfl
omit [Fintype V] in
@[simp] theorem ins_some (a : V) (x : Rest a) : ins a (some x) = x := rfl
theorem split {M : Type} [AddCommMonoid M] (f : V → M) (a : V) : (∑ x, f x) = f a + ∑ x : Rest a, f x := by
  calc _ = ∑ x, f (ins a x) := ((ins a).sum_comp f).symm
       _ = _ := by rw [Fintype.sum_option]; rfl

theorem inc_split (A : Rel V) (a : V) (x : Rest a) :
    inc A x = bit (A a x) + inc (cardRel A a) x := split _ a

-- C(a) = edges on the card + arcs emitted by a to the rest.
def sourceScore (A : Rel V) (a : V) := edges (cardRel A a) + ∑ x : Rest a, bit (A a x)
theorem score_eq (A : Rel V) (a : V) : edges A = inc A a + sourceScore A a := by
  rw [edges, split _ a]
  simp_rw [inc_split A a, Finset.sum_add_distrib]
  unfold sourceScore edges
  omega

theorem inc_iso (A : Rel V) (B : Rel W) (e : V ≃ W) (h : ∀ x y, A x y ↔ B (e x) (e y))
    (y : V) : inc A y = inc B (e y) := by
  unfold inc
  rw [← e.sum_comp (fun z => bit (B z (e y)))]
  exact Finset.sum_congr rfl fun x _ => congrArg bit (propext (h x y))
theorem edge_iso (A : Rel V) (B : Rel W) (e : V ≃ W) (h : ∀ x y, A x y ↔ B (e x) (e y)) :
    edges A = edges B := by
  unfold edges
  rw [← e.sum_comp (inc B)]
  exact Finset.sum_congr rfl fun x _ => inc_iso A B e h x

-- If no two consecutive integers belong to the common indegree palette D,
-- a card indegree k identifies an outgoing arc from the deleted vertex
-- exactly when k does not belong to D.
theorem decode (A : Rel V) (a : V) (D : ℕ → Prop) (hD : ∀ k, D k → ¬ D (k+1))
    (full : ∀ x, D (inc A x)) (x : Rest a) :
    A a x ↔ ¬ D (inc (cardRel A a) x) := by
  have ha := full (x : V)
  rw [inc_split A a x] at ha
  by_cases hx : A a x
  · simp [bit,hx] at ha
    exact ⟨fun _ h => hD _ h (by simpa only [Nat.add_comm 1] using ha), fun _ => hx⟩
  · simp [bit,hx] at ha
    exact ⟨fun h => False.elim (hx h), fun no => False.elim (no ha)⟩

theorem outgoing_iso (A : Rel V) (B : Rel W) (a : V) (b : W)
    (e : Rest a ≃ Rest b) (h : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (D : ℕ → Prop) (hD : ∀ k, D k → ¬ D (k+1))
    (fa : ∀ x, D (inc A x)) (fb : ∀ x, D (inc B x))
    (x : Rest a) : A a x ↔ B b (e x) := by
  rw [decode A a D hD fa,decode B b D hD fb,inc_iso _ _ e h]

theorem score_iso (A : Rel V) (B : Rel W) (a : V) (b : W)
    (e : Rest a ≃ Rest b) (h : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (D : ℕ → Prop) (hD : ∀ k, D k → ¬ D (k+1))
    (fa : ∀ x, D (inc A x)) (fb : ∀ x, D (inc B x)) :
    sourceScore A a = sourceScore B b := by
  unfold sourceScore
  rw [edge_iso _ _ e h, ← e.sum_comp (fun z => bit (B b z))]
  congr 1
  exact Finset.sum_congr rfl fun x _ => congrArg bit (propext (outgoing_iso A B a b e h D hD fa fb x))

theorem inc_zero (A : Rel V) (a : V) : inc A a = 0 ↔ ∀ x, ¬ A x a := by
  constructor
  · intro h x hxa
    have le : bit (A x a) ≤ inc A a :=
      Finset.single_le_sum (f := fun z => bit (A z a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    simp [bit,hxa,h] at le
  · intro h
    simp [inc,bit,h]

theorem get_source [Nonempty V] (A : Rel V) (wa : WellFounded A) : ∃ a, inc A a = 0 := by
  obtain ⟨a, _, ha⟩ := wa.has_min Set.univ Set.univ_nonempty
  exact ⟨a, (inc_zero A a).2 (fun x => ha x (Set.mem_univ x))⟩

theorem gapDeck [Nonempty V] [Nonempty W] (A : Rel V) (B : Rel W)
    (wa : WellFounded A) (wb : WellFounded B) (D : ℕ → Prop) (hD : ∀ k, D k → ¬ D (k+1))
    (fa : ∀ x, D (inc A x)) (fb : ∀ x, D (inc B x))
    (deck : ∃ m : V ≃ W, ∀ a, Iso (cardRel A a) (cardRel B (m a))) : Iso A B := by
  obtain ⟨m, cards⟩ := deck
  have hs (v : V) : sourceScore A v = sourceScore B (m v) := by
    obtain ⟨e,he⟩ := cards v
    exact score_iso A B v (m v) e he D hD fa fb
  obtain ⟨a, ha⟩ := get_source A wa
  obtain ⟨b, hb⟩ := get_source B wb
  have h1 := score_eq A a
  have h2 := score_eq B (m a)
  have h3 := score_eq A (m.symm b)
  have h4 := score_eq B b
  have h5 := hs a
  have h6 := hs (m.symm b)
  rw [m.apply_symm_apply] at h6
  have hmb : inc B (m a) = 0 := by omega
  obtain ⟨e,he⟩ := cards a
  let t : V ≃ W := (ins a).symm.trans ((Equiv.optionCongr e).trans (ins (m a)))
  refine ⟨t, fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (ins a).surjective x
  obtain ⟨y,rfl⟩ := (ins a).surjective y
  have calcT (x : Option (Rest a)) : t (ins a x) = ins (m a) (e.optionCongr x) := by simp [t]
  rw [calcT,calcT]
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false ((inc_zero A a).1 ha a) ((inc_zero B _).1 hmb _)
    | some y => exact outgoing_iso A B a (m a) e he D hD fa fb y
  | some x =>
    cases y with
    | none => exact iff_of_false ((inc_zero A a).1 ha _) ((inc_zero B _).1 hmb _)
    | some y => exact he x y

end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

def z (p : Prop) : ℤ := if p then 1 else 0
theorem cast_bit (p : Prop) : (bit p : ℤ) = z p := by by_cases h : p <;> simp [h,bit,z]
def hist (A : Rel V) (k : ℕ) := ∑ x, z (inc A x = k)
def lifted (A : Rel V) (k : ℕ) (a x : V) :=
  if a = x then (0 : ℤ) else z (inc A x = k + bit (A a x))

theorem lifted_sum (A : Rel V) (k : ℕ) (a : V) :
    (∑ x, lifted A k a x) = hist (cardRel A a) k := by
  rw [split (lifted A k a) a]
  simp only [lifted, ite_true, eq_self, zero_add, hist]
  refine sum_congr rfl fun x _ => ?_
  rw [if_neg (Ne.symm x.property), inc_split A a x]
  congr 1
  apply propext
  omega

theorem expanded (A : Rel V) (nr : ∀ a, ¬ A a a) (k : ℕ) (a x : V) :
    lifted A k a x = z (inc A x = k) * (1 - z (A a x)) +
     z (inc A x = k+1) * z (A a x) - (if a = x then z (inc A x = k) else 0) := by
  by_cases eq : a = x
  · subst x
    simp [lifted,z,nr]
  · by_cases edge : A a x <;> simp [lifted,bit,z,eq,edge]

theorem total_z (A : Rel V) (x : V) : (∑ a, z (A a x)) = (inc A x : ℤ) := by
  simp [inc,cast_bit]
theorem one_column (A : Rel V) (nr : ∀ a, ¬ A a a) (k : ℕ) (x : V) :
    (∑ a, lifted A k a x) =
     z (inc A x = k) * ((Fintype.card V : ℤ) - 1 - k) +
     z (inc A x = k+1) * (k+1 : ℤ) := by
  simp_rw [expanded A nr]
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,total_z]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  by_cases h0 : inc A x = k
  · rw [h0]
    simp [z]
    ring
  · by_cases h1 : inc A x = k+1
    · rw [h1]
      simp [z]
    · simp [z,h0,h1]

def tHist (A : Rel V) (k : ℕ) := ∑ a, hist (cardRel A a) k
theorem recurrence (A : Rel V) (nr : ∀ a, ¬ A a a) (k : ℕ) :
    tHist A k = ((Fintype.card V : ℤ) - 1 - k) * hist A k + (k+1 : ℤ) * hist A (k+1) := by
  unfold tHist
  simp_rw [←lifted_sum A k]
  rw [sum_comm]
  simp_rw [one_column A nr]
  rw [sum_add_distrib,←sum_mul,←sum_mul]
  unfold hist
  ring
theorem hist_iso (A : Rel V) (B : Rel W) (e : V ≃ W) (he : ∀ x y, A x y ↔ B (e x) (e y))
    (k : ℕ) : hist A k = hist B k := by
  unfold hist
  rw [←e.sum_comp (fun y => z (inc B y = k))]
  exact sum_congr rfl fun x _ => by rw [inc_iso A B e he]
theorem tHist_iso (A : Rel V) (B : Rel W) (m : V ≃ W)
    (cards : ∀ a, Iso (cardRel A a) (cardRel B (m a))) (k : ℕ) : tHist A k = tHist B k := by
  unfold tHist
  rw [←m.sum_comp (fun b => hist (cardRel B b) k)]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨e,he⟩ := cards x
  exact hist_iso _ _ e he k
theorem bounds_hist (A : Rel V) (k : ℕ) : 0 ≤ hist A k ∧ hist A k ≤ Fintype.card V := by
  constructor
  · exact sum_nonneg fun x _ => by by_cases h : inc A x = k <;> simp [z,h]
  · calc
      _ ≤ ∑ _x : V, (1 : ℤ) := sum_le_sum fun x _ => by by_cases h : inc A x = k <;> simp [z,h]
      _ = _ := by simp

theorem same_hist {n : ℕ} (hn : 5 ≤ n) (A B : Rel (Fin n))
    (na : ∀ a, ¬ A a a) (nb : ∀ b, ¬ B b b)
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ a, Iso (cardRel A a) (cardRel B (m a))) :
    ∀ k, hist A k = hist B k := by
  obtain ⟨m, hm⟩ := deck
  let d (k : ℕ) := hist A k - hist B k
  have hrecur (k : ℕ) : ((n:ℤ)-1-k) * d k + (k+1:ℤ)*d (k+1) = 0 := by
    have h := tHist_iso A B m hm k
    rw [recurrence A na,recurrence B nb,Fintype.card_fin] at h
    dsimp [d]
    linear_combination h
  have r0 := hrecur 0
  have r1 := hrecur 1
  norm_num at r0 r1
  have h2 : 2 * d 2 = ((n:ℤ)-2) * (n-1 : ℤ) * d 0 := by
    linear_combination r1 - ((n:ℤ)-2)*r0
  have n5 : (5:ℤ) ≤ n := by exact_mod_cast hn
  have ppos : 0 ≤ ((n:ℤ)-2) * (n-1 : ℤ) := mul_nonneg (by omega) (by omega)
  have plg : 2*(n:ℤ) < ((n:ℤ)-2) * (n-1 : ℤ) := by
    nlinarith [mul_nonneg (show (0:ℤ) ≤ n-5 by omega) (show (0:ℤ) ≤ n by omega)]
  have da := bounds_hist A 2
  have db := bounds_hist B 2
  rw [Fintype.card_fin] at da db
  have lo : -(n:ℤ) ≤ d 2 := by dsimp [d]; omega
  have hi : d 2 ≤ (n:ℤ) := by dsimp [d]; omega
  have zero : d 0 = 0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with neg|pos
    · have hq := mul_nonneg ppos (show 0 ≤ -(d 0)-1 by omega)
      nlinarith
    · have hq := mul_nonneg ppos (show 0 ≤ d 0-1 by omega)
      nlinarith
  have allz : ∀ k, d k = 0 := by
    intro k
    induction k with
    | zero => exact zero
    | succ k ih =>
      have hr := hrecur k
      rw [ih,mul_zero,zero_add] at hr
      exact (mul_eq_zero.mp hr).resolve_left (by positivity)
  intro k
  have h := allz k
  dsimp [d] at h
  omega

theorem gapDeck_oneSide {n : ℕ} (hn : 5 ≤ n) (A B : Rel (Fin n))
    (wa : WellFounded A) (wb : WellFounded B) (D : ℕ → Prop) (hD : ∀ k, D k → ¬ D (k+1))
    (fa : ∀ x, D (inc A x)) (deck : ∃ m : Equiv.Perm (Fin n), ∀ a, Iso (cardRel A a) (cardRel B (m a))) :
    Iso A B := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply gapDeck A B wa wb D hD fa _ deck
  intro b
  let k := inc B b
  by_contra bad
  have hz : hist A k = 0 := by
    apply sum_eq_zero
    intro x _
    have ne : inc A x ≠ k := fun he => bad (he ▸ fa x : D k)
    simp [z,ne]
  have hb : (1:ℤ) ≤ hist B k := by
    have le : z (inc B b = k) ≤ hist B k := single_le_sum (f:=fun y => z (inc B y = k))
      (fun y _ => by by_cases h : inc B y = k <;> simp [z,h]) (mem_univ b)
    simpa [k,z] using le
  have heq := same_hist hn A B (fun a => wa.irrefl.irrefl a) (fun b => wb.irrefl.irrefl b) deck k
  omega
end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

def cum (A : Rel V) (k : ℕ) := ∑ x, z (inc A x ≤ k)
def boundary (A : Rel V) (a : V) (k : ℕ) :=
  ∑ x : Rest a, z (inc (cardRel A a) x = k ∧ A a x)

theorem cum0 (A : Rel V) : cum A 0 = hist A 0 := by
  simp [cum,hist]
theorem cum_next (A : Rel V) (k : ℕ) : cum A (k+1) = cum A k + hist A (k+1) := by
  unfold cum hist
  rw [←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : inc A x ≤ k
  · have h' : inc A x ≤ k+1 := by omega
    have ne : inc A x ≠ k+1 := by omega
    simp [z,h,h',ne]
  · by_cases eq : inc A x = k+1
    · simp [z,eq]
    · have h' : ¬ inc A x ≤ k+1 := by omega
      simp [z,h,h',eq]
theorem cum_from_hist (A : Rel V) (B : Rel W) (h : ∀ k, hist A k = hist B k) :
    ∀ k, cum A k = cum B k := by
  intro k
  induction k with
  | zero => rw [cum0,cum0,h]
  | succ k ih => rw [cum_next,cum_next,ih,h]
theorem cum_card (A : Rel V) (a : V) (k : ℕ) :
    cum (cardRel A a) k = cum A k - z (inc A a ≤ k) + boundary A a k := by
  unfold cum boundary
  rw [split (fun x => z (inc A x ≤ k)) a]
  ring_nf
  rw [←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [inc_split A a x]
  by_cases ha : A a x
  · simp only [bit,ha,if_true,and_true]
    by_cases h : inc (cardRel A a) x < k
    · have h1 : inc (cardRel A a) x ≤ k := by omega
      have h2 : 1 + inc (cardRel A a) x ≤ k := by omega
      have h3 : inc (cardRel A a) x ≠ k := by omega
      simp [z,h1,h2,h3]
    · by_cases e : inc (cardRel A a) x = k
      · simp [e,z]
      · have h1 : ¬ inc (cardRel A a) x ≤ k := by omega
        have h2 : ¬ 1 + inc (cardRel A a) x ≤ k := by omega
        simp [z,h1,h2,e]
  · simp [bit,ha,z]

theorem bound_nonneg (A : Rel V) (a : V) (k : ℕ) : 0 ≤ boundary A a k :=
  sum_nonneg fun x _ => by by_cases h : inc (cardRel A a) x = k ∧ A a x <;> simp [z,h]
theorem boundary_iso (A : Rel V) (B : Rel W) (a : V) (b : W)
    (e : Rest a ≃ Rest b) (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (full : ∀ k, hist A k = hist B k) (ha : inc A a = 0) (clean : boundary A a 0 = 0) :
    inc B b = 0 ∧ ∀ k, boundary A a k = boundary B b k := by
  have hc := cum_from_hist A B full
  have hd := cum_from_hist _ _ (hist_iso _ _ e he)
  have hc0 := hc 0
  have hd0 := hd 0
  rw [cum_card,cum_card,ha,clean] at hd0
  by_cases hb : inc B b = 0
  · refine ⟨hb, fun k => ?_⟩
    have h := hd k
    rw [cum_card,cum_card,ha,hb,hc] at h
    omega
  · have hh := bound_nonneg B b 0
    simp [z,hb] at hd0
    omega

-- Equality of every fibre count recovers a marking constant on each fibre;
-- no matching hypothesis on the other marking is needed.
theorem restore_fibres (g : V → ℕ) (p q : V → Prop)
    (mono : ∀ x y, g x = g y → (p x ↔ p y))
    (counts : ∀ k, (∑ x, z (g x = k ∧ p x)) = ∑ x, z (g x = k ∧ q x)) :
    ∀ x, p x ↔ q x := by
  intro x
  by_cases hp : p x
  · refine iff_of_true hp ?_
    by_contra hq
    have le (y : V) : z (g y = g x ∧ q y) ≤ z (g y = g x ∧ p y) := by
      by_cases hg : g y = g x
      · have hy := (mono y x hg).2 hp
        by_cases qy : q y <;> simp [z,hg,hy,qy]
      · simp [z,hg]
    have lt : z (g x = g x ∧ q x) < z (g x = g x ∧ p x) := by simp [z,hq,hp]
    have hs := sum_lt_sum (s:=univ) (fun y _ => le y) ⟨x,mem_univ _,lt⟩
    rw [counts (g x)] at hs
    omega
  · refine iff_of_false hp ?_
    intro hq
    have le (y : V) : z (g y = g x ∧ p y) ≤ z (g y = g x ∧ q y) := by
      by_cases hg : g y = g x
      · have hy : ¬ p y := fun h => hp ((mono y x hg).1 h)
        by_cases qy : q y <;> simp [z,hg,hy,qy]
      · simp [z,hg]
    have lt : z (g x = g x ∧ p x) < z (g x = g x ∧ q x) := by simp [z,hq,hp]
    have hs := sum_lt_sum (s:=univ) (fun y _ => le y) ⟨x,mem_univ _,lt⟩
    rw [counts (g x)] at hs
    omega

theorem restore_out (A : Rel V) (B : Rel W) (a : V) (b : W) (e : Rest a ≃ Rest b)
    (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (uniform : ∀ x y : Rest a, inc (cardRel A a) x = inc (cardRel A a) y → (A a x ↔ A a y))
    (hk : ∀ k, boundary A a k = boundary B b k) :
    ∀ x : Rest a, A a x ↔ B b (e x) := by
  have hmatch := restore_fibres (inc (cardRel A a)) (fun x => A a x) (fun x => B b (e x)) uniform
  apply hmatch
  intro k
  calc
      _ = boundary B b k := hk k
      _ = ∑ x : Rest a, z (inc (cardRel B b) (e x) = k ∧ B b (e x)) :=
        (e.sum_comp (fun y : Rest b => z (inc (cardRel B b) y = k ∧ B b (y : W)))).symm
      _ = _ := sum_congr rfl fun x _ => by rw [inc_iso _ _ e he]

theorem clean_source {n : ℕ} (hn : 5 ≤ n) (A B : Rel (Fin n)) (na : ∀ x, ¬ A x x) (nb : ∀ x, ¬ B x x)
    (a : Fin n) (ha : inc A a = 0) (clean : boundary A a 0 = 0)
    (uniform : ∀ x y : Rest a, inc (cardRel A a) x = inc (cardRel A a) y → (A a x ↔ A a y))
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) : Iso A B := by
  have full := same_hist hn A B na nb deck
  obtain ⟨m,hm⟩ := deck
  obtain ⟨e,he⟩ := hm a
  obtain ⟨hb,hk⟩ := boundary_iso A B a (m a) e he full ha clean
  have changeF (F G : Fintype (Rest a)) (x : Rest a) :
      @inc _ F (cardRel A a) x = @inc _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  have out := restore_out A B a (m a) e he (fun x y h =>
    uniform x y ((changeF _ _ x).trans (h.trans (changeF _ _ y)))) hk
  let t : Fin n ≃ Fin n := (ins a).symm.trans (e.optionCongr.trans (ins (m a)))
  refine ⟨t, fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (ins a).surjective x
  obtain ⟨y,rfl⟩ := (ins a).surjective y
  have calcT (x : Option (Rest a)) : t (ins a x) = ins (m a) (e.optionCongr x) := by simp [t]
  rw [calcT,calcT]
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false ((inc_zero A a).1 ha a) ((inc_zero B _).1 hb _)
    | some y => exact out y
  | some x =>
    cases y with
    | none => exact iff_of_false ((inc_zero A a).1 ha _) ((inc_zero B _).1 hb _)
    | some y => exact he x y

end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
def out (A : Rel V) := inc (Function.swap A)
def jhist (A : Rel V) (i j : ℕ) := ∑ x, z (inc A x = i ∧ out A x = j)
def jlift (A : Rel V) (i j : ℕ) (a x : V) :=
  if a = x then (0 : ℤ)
  else z (inc A x = i + bit (A a x) ∧ out A x = j + bit (A x a))

theorem out_split (A : Rel V) (a : V) (x : Rest a) :
    out A x = bit (A x a) + out (cardRel A a) x := inc_split (Function.swap A) a x

theorem jlift_sum (A : Rel V) (i j : ℕ) (a : V) :
    (∑ x, jlift A i j a x) = jhist (cardRel A a) i j := by
  rw [split (jlift A i j a) a]
  simp only [jlift, ite_true, eq_self, zero_add,jhist]
  apply sum_congr rfl
  intro x _
  rw [if_neg (Ne.symm x.property),inc_split A a x,out_split A a x]
  congr 1
  apply propext
  omega

theorem jexpanded (A : Rel V) (wa : WellFounded A) (i j : ℕ) (a x : V) :
    jlift A i j a x =
      z (inc A x = i ∧ out A x = j) * (1 - z (A a x) - z (A x a)) +
      z (inc A x = i+1 ∧ out A x = j) * z (A a x) +
      z (inc A x = i ∧ out A x = j+1) * z (A x a) -
      (if a=x then z (inc A x = i ∧ out A x = j) else 0) := by
  have nr : ∀ a, ¬ A a a := fun a => wa.irrefl.irrefl a
  by_cases e : a=x
  · subst x
    simp [jlift,z,nr]
  · have asym : A a x → ¬ A x a := by
      intro h1 h2
      exact wa.transGen.irrefl.irrefl a
        ((Relation.TransGen.single h1).trans (Relation.TransGen.single h2))
    by_cases h : A a x
    · simp [jlift,bit,z,e,h,asym h]
    · by_cases k : A x a <;> simp [jlift,bit,z,e,h,k]

theorem jcolumn (A : Rel V) (wa : WellFounded A) (i j : ℕ) (x : V) :
    (∑ a, jlift A i j a x) =
     z (inc A x = i ∧ out A x = j) * ((Fintype.card V : ℤ) - 1 - i - j) +
     z (inc A x = i+1 ∧ out A x = j) * (i+1 : ℤ) +
     z (inc A x = i ∧ out A x = j+1) * (j+1 : ℤ) := by
  simp_rw [jexpanded A wa]
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    sum_sub_distrib,sum_sub_distrib,total_z,total_z (Function.swap A)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  change z (inc A x = i ∧ out A x = j) * ((Fintype.card V : ℤ) - inc A x - out A x) +
    z (inc A x = i+1 ∧ out A x = j) * (inc A x : ℤ) +
    z (inc A x = i ∧ out A x = j+1) * (out A x : ℤ) - z (inc A x=i ∧ out A x=j) = _
  by_cases h0 : inc A x = i ∧ out A x = j
  · simp [z,h0]
    ring
  · by_cases h1 : inc A x = i+1 ∧ out A x = j
    · simp [z,h1]
    · by_cases h2 : inc A x = i ∧ out A x = j+1
      · simp [z,h2]
      · simp [z,h0,h1,h2]

def jt (A : Rel V) (i j : ℕ) := ∑ a, jhist (cardRel A a) i j
theorem jrecur (A : Rel V) (wa : WellFounded A) (i j : ℕ) :
    jt A i j = ((Fintype.card V : ℤ)-1-i-j)*jhist A i j +
      (i+1 : ℤ)*jhist A (i+1) j + (j+1 : ℤ)*jhist A i (j+1) := by
  unfold jt
  simp_rw [←jlift_sum A i j]
  rw [sum_comm]
  simp_rw [jcolumn A wa]
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,←sum_mul]
  unfold jhist
  ring

theorem jhist_iso (A : Rel V) (B : Rel W) (e : V ≃ W)
    (he : ∀ x y, A x y ↔ B (e x) (e y)) (i j : ℕ) : jhist A i j = jhist B i j := by
  unfold jhist
  rw [←e.sum_comp (fun y => z (inc B y = i ∧ out B y = j))]
  apply sum_congr rfl
  intro x _
  rw [inc_iso A B e he x]
  have h := inc_iso (Function.swap A) (Function.swap B) e (fun x y => he y x) x
  exact congrArg (fun v => z (inc B (e x) = i ∧ v = j)) h

-- Top two diagonals, not all coefficients: enough to kill the formal
-- homogeneous ambiguity in two-variable degree deletion.
theorem joint_kernel (n : ℕ) (hn : 9 ≤ n) (d : ℕ → ℕ → ℤ)
    (high : ∀ i j, n ≤ i+j → d i j = 0)
    (top : ∀ i j, i+j=n-1 → -1 ≤ d i j ∧ d i j ≤ 1)
    (near : ∀ i j, i+j=n-2 → -2 ≤ d i j ∧ d i j ≤ 2)
    (r : ∀ i j, ((n:ℤ)-1-i-j)*d i j + (i+1:ℤ)*d (i+1) j + (j+1:ℤ)*d i (j+1) = 0) :
    ∀ i j, d i j = 0 := by
  have tzero : ∀ i, i ≤ n-1 → d i (n-1-i) = 0 := by
    intro i hi
    induction i with
    | zero =>
      have h := r 0 (n-2)
      have t := top 0 (n-1) (by omega)
      have t' := top 1 (n-2) (by omega)
      have ne := near 0 (n-2) (by omega)
      have e : (n:ℤ)-1-(n-2:ℕ) = 1 := by omega
      have e' : n-2+1 = n-1 := by omega
      simp only [Nat.cast_zero,sub_zero,zero_add,one_mul,e,e'] at h
      by_contra bad
      simp only [Nat.sub_zero] at bad
      rcases lt_or_gt_of_ne bad with hneg|hpos
      · have val : d 0 (n-1) = -1 := by omega
        rw [val] at h
        nlinarith
      · have val : d 0 (n-1) = 1 := by omega
        rw [val] at h
        nlinarith
    | succ i ih =>
      have iz := ih (by omega)
      have h := r i (n-2-i)
      have ne := near i (n-2-i) (by omega)
      have ti := top (i+1) (n-2-i) (by omega)
      have ec : (n:ℤ)-1-i-(n-2-i:ℕ) = 1 := by omega
      have e1 : n-2-i+1=n-1-i := by omega
      have e2 : n-1-(i+1)=n-2-i := by omega
      rw [ec,e1,iz,mul_zero,add_zero,one_mul] at h
      rw [e2]
      by_cases small : i+1 ≤ 2
      · have h' := r (i+1) (n-3-i)
        have ne' := near (i+1) (n-3-i) (by omega)
        have ti' := top (i+2) (n-3-i) (by omega)
        have ec' : (n:ℤ)-1-(i+1:ℕ)-(n-3-i:ℕ) = 1 := by omega
        have e3 : n-3-i+1=n-2-i := by omega
        rw [ec',e3,one_mul] at h'
        by_contra bad
        rcases lt_or_gt_of_ne bad with hneg|hpos
        · have val : d (i+1) (n-2-i) = -1 := by omega
          rw [val] at h'
          have bound := mul_le_mul_of_nonneg_left ti'.2 (show (0:ℤ) ≤ (i+1:ℕ)+1 by positivity)
          nlinarith
        · have val : d (i+1) (n-2-i) = 1 := by omega
          rw [val] at h'
          have bound := mul_le_mul_of_nonneg_left ti'.1 (show (0:ℤ) ≤ (i+1:ℕ)+1 by positivity)
          nlinarith
      · by_contra bad
        rcases lt_or_gt_of_ne bad with hneg|hpos
        · have val : d (i+1) (n-2-i) = -1 := by omega
          rw [val] at h
          omega
        · have val : d (i+1) (n-2-i) = 1 := by omega
          rw [val] at h
          omega
  have term : ∀ i j, i+j ≥ n-1 → d i j = 0 := by
    intro i j h
    by_cases h' : n ≤ i+j
    · exact high i j h'
    · have eq : n-1-i = j := by omega
      simpa only [eq] using tzero i (by omega)
  have lower (k : ℕ) : ∀ i j, n-1 ≤ i+j+k → d i j = 0 := by
    induction k with
    | zero => intro i j h; exact term i j (by omega)
    | succ k ih =>
      intro i j h
      by_cases h' : n-1 ≤ i+j+k
      · exact ih i j h'
      · have h1 := ih (i+1) j (by omega)
        have h2 := ih i (j+1) (by omega)
        have hh := r i j
        rw [h1,h2,mul_zero,mul_zero,add_zero,add_zero] at hh
        exact (mul_eq_zero.mp hh).resolve_left (by omega)
  intro i j
  exact lower n i j (by omega)
end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical

def RankCarrier (n : ℕ) := Fin n

theorem topo_rank {n : ℕ} (A : Rel (Fin n)) (wa : WellFounded A) :
    ∃ e : Equiv.Perm (Fin n), ∀ x y, A x y → e x < e y := by
  let T (a b : RankCarrier n) := Relation.TransGen A (show Fin n from a) (show Fin n from b)
  have ir (a : RankCarrier n) : ¬ T a a := wa.transGen.irrefl.irrefl (show Fin n from a)
  letI : PartialOrder (RankCarrier n) :=
    { le := fun a b => a = b ∨ T a b
      lt := fun a b => (a = b ∨ T a b) ∧ ¬ (b = a ∨ T b a)
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun a => Or.inl rfl
      le_trans := by
        intro a b c ab bc
        rcases ab with rfl|ab
        · exact bc
        rcases bc with rfl|bc
        · exact Or.inr ab
        · exact Or.inr (ab.trans bc)
      le_antisymm := by
        intro a b ab ba
        rcases ab with eq|ab
        · exact eq
        rcases ba with eq|ba
        · exact eq.symm
        · exact False.elim (ir a (ab.trans ba)) }
  let E := LinearExtension (RankCarrier n)
  let f : Fin n ≃ E :=
    ⟨fun x => x, fun y => y, fun _ => rfl, fun _ => rfl⟩
  letI : Fintype E := Fintype.ofEquiv _ f
  letI : LinearOrder E := inferInstanceAs (LinearOrder (LinearExtension (RankCarrier n)))
  have hcard : Fintype.card E = n := by
    rw [←Fintype.card_congr f,Fintype.card_fin]
  let g : Fin n ≃o E := Fintype.orderIsoFinOfCardEq E hcard
  refine ⟨f.trans g.symm.toEquiv, fun x y h => ?_⟩
  have ne : f x ≠ f y := by
    intro eq
    have := f.injective eq
    subst y
    exact wa.irrefl.irrefl x h
  have le : (show RankCarrier n from x) ≤ (show RankCarrier n from y) := Or.inr (Relation.TransGen.single h)
  have he0 := (toLinearExtension : RankCarrier n →o E).monotone le
  have he : f x ≤ f y := he0
  exact g.symm.strictMono (lt_of_le_of_ne he ne)

theorem sum_bit_filter {V : Type} [Fintype V] (f : V → Prop) :
    (∑ x, bit (f x)) = (univ.filter f).card := by
  rw [card_eq_sum_ones,sum_filter]
  rfl

theorem rank_bounds {n : ℕ} (A : Rel (Fin n)) (e : Equiv.Perm (Fin n))
    (h : ∀ x y, A x y → e x < e y) (x : Fin n) :
    inc A x ≤ (e x : ℕ) ∧ inc (Function.swap A) x ≤ n - 1 - (e x : ℕ) := by
  constructor
  · rw [inc,sum_bit_filter]
    calc
      _ = ((univ.filter fun y => A y x).map e.toEmbedding).card := (card_map _).symm
      _ ≤ (Iio (e x)).card := card_le_card (by
        intro y hy
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
        exact mem_Iio.mpr (h u x ((mem_filter.mp hu).2)))
      _ = _ := Fin.card_Iio _
  · rw [inc,sum_bit_filter]
    calc
      _ = ((univ.filter fun y => A x y).map e.toEmbedding).card := (card_map _).symm
      _ ≤ (Ioi (e x)).card := card_le_card (by
        intro y hy
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
        exact mem_Ioi.mpr (h x u ((mem_filter.mp hu).2)))
      _ = _ := Fin.card_Ioi _

theorem rank_bucket {n : ℕ} (A : Rel (Fin n)) (wa : WellFounded A) (i j : ℕ) :
    (univ.filter (fun x => inc A x = i ∧ inc (Function.swap A) x = j)).card ≤ n-i-j := by
  obtain ⟨e,he⟩ := topo_rank A wa
  let s : Finset (Fin n) := univ.filter (fun x => inc A x = i ∧ inc (Function.swap A) x = j)
  let t : Finset ℕ := (s.map e.toEmbedding).map Fin.valEmbedding
  have ht : t ⊆ Ico i (n-j) := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    have hx' := (mem_filter.mp hx).2
    have rb := rank_bounds A e he x
    rw [hx'.1,hx'.2] at rb
    have vv := (e x).isLt
    apply mem_Ico.mpr
    change i ≤ (e x : ℕ) ∧ (e x : ℕ) < n-j
    omega
  calc s.card = t.card := by simp [t]
       _ ≤ (Ico i (n-j)).card := card_le_card ht
       _ = n-i-j := by rw [Nat.card_Ico]; omega

end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

theorem jhist_card {n : ℕ} (A : Rel (Fin n)) (i j : ℕ) :
    jhist A i j = ((univ.filter fun x => inc A x = i ∧ out A x = j).card : ℤ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum,Finset.sum_filter]
  push_cast
  unfold jhist z
  apply sum_congr rfl
  intro x _
  split <;> simp_all

theorem jt_iso (A : Rel V) (B : Rel W) (m : V ≃ W)
    (cards : ∀ a, Iso (cardRel A a) (cardRel B (m a))) (i j : ℕ) :
    jt A i j = jt B i j := by
  unfold jt
  rw [←m.sum_comp (fun b => jhist (cardRel B b) i j)]
  apply sum_congr rfl
  intro a _
  obtain ⟨e,he⟩ := cards a
  exact jhist_iso _ _ e he i j

theorem same_jhist {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n))
    (wa : WellFounded A) (wb : WellFounded B)
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ a, Iso (cardRel A a) (cardRel B (m a))) :
    ∀ i j, jhist A i j = jhist B i j := by
  obtain ⟨m,hm⟩ := deck
  let d (i j : ℕ) := jhist A i j - jhist B i j
  have abounds (i j : ℕ) (G : Rel (Fin n)) (wg : WellFounded G) :
      0 ≤ jhist G i j ∧ jhist G i j ≤ ((n-i-j : ℕ) : ℤ) := by
    rw [jhist_card]
    refine ⟨by positivity, ?_⟩
    exact_mod_cast rank_bucket G wg i j
  have dr (i j : ℕ) :
      ((n:ℤ)-1-i-j)*d i j + (i+1:ℤ)*d (i+1) j + (j+1:ℤ)*d i (j+1) = 0 := by
    have e := jt_iso A B m hm i j
    rw [jrecur A wa,jrecur B wb,Fintype.card_fin] at e
    dsimp [d]
    linear_combination e
  have hz : ∀ i j, d i j = 0 := by
    apply joint_kernel n hn d _ _ _ dr
    · intro i j h
      have ha := abounds i j A wa
      have hb := abounds i j B wb
      have eq : n-i-j=0 := by omega
      rw [eq] at ha hb
      dsimp [d]
      omega
    · intro i j h
      have ha := abounds i j A wa
      have hb := abounds i j B wb
      have eq : n-i-j=1 := by omega
      rw [eq] at ha hb
      dsimp [d]
      omega
    · intro i j h
      have ha := abounds i j A wa
      have hb := abounds i j B wb
      have eq : n-i-j=2 := by omega
      rw [eq] at ha hb
      dsimp [d]
      omega
  intro i j
  have h := hz i j
  dsimp [d] at h
  omega

def jointSupport (A : Rel V) (i j : ℕ) := ∃ x, inc A x = i ∧ out A x = j
theorem support_joint (A : Rel V) (B : Rel W) (h : ∀ i j, jhist A i j = jhist B i j) :
    ∀ i j, jointSupport A i j ↔ jointSupport B i j := by
  intro i j
  have pos (G : Rel V) : jointSupport G i j ↔ 0 < jhist G i j := by
    constructor
    · rintro ⟨x,hx⟩
      have hh := single_le_sum (f:=fun y => z (inc G y = i ∧ out G y = j))
        (fun y _ => by by_cases hy : inc G y=i ∧ out G y=j <;> simp [z,hy]) (mem_univ x)
      change z _ ≤ jhist G i j at hh
      simp [z,hx] at hh
      omega
    · intro p
      by_contra ng
      have hz : jhist G i j=0 := by
        apply sum_eq_zero
        intro x _
        have ne : ¬ (inc G x=i ∧ out G x=j) := fun hx => ng ⟨x,hx⟩
        simp [z,ne]
      omega
  have pos' (G : Rel W) : jointSupport G i j ↔ 0 < jhist G i j := by
    constructor
    · rintro ⟨x,hx⟩
      have hh := single_le_sum (f:=fun y => z (inc G y = i ∧ out G y = j))
        (fun y _ => by by_cases hy : inc G y=i ∧ out G y=j <;> simp [z,hy]) (mem_univ x)
      change z _ ≤ jhist G i j at hh
      simp [z,hx] at hh
      omega
    · intro p
      by_contra ng
      have hz : jhist G i j=0 := by
        apply sum_eq_zero
        intro x _
        have ne : ¬ (inc G x=i ∧ out G x=j) := fun hx => ng ⟨x,hx⟩
        simp [z,ne]
      omega
  rw [pos A,pos' B,h]
def jointSeparated (A : Rel V) :=
   ∀ i j, (jointSupport A i j → ¬ jointSupport A (i+1) j ∧ ¬ jointSupport A i (j+1)) ∧
     (jointSupport A (i+1) j → ¬ jointSupport A i (j+1))

theorem decode_joint (A : Rel V) (B : Rel W) (wa : WellFounded A) (wb : WellFounded B) (a : V) (b : W)
    (e : Rest a ≃ Rest b) (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (h : ∀ i j, jointSupport A i j ↔ jointSupport B i j) (sep : jointSeparated A) (x : Rest a) :
    (A a x ↔ B b (e x)) ∧ (A x a ↔ B (e x) b) := by
  let i := inc (cardRel A a) x
  let j := out (cardRel A a) x
  have ib : inc (cardRel B b) (e x)=i := (inc_iso _ _ e he x).symm
  have jb : out (cardRel B b) (e x)=j :=
    (inc_iso (Function.swap (cardRel A a)) (Function.swap (cardRel B b)) e (fun x y => he y x) x).symm
  have ia : inc A x = i+bit (A a x) := by rw [inc_split]; omega
  have ja : out A x = j+bit (A x a) := by rw [out_split]; omega
  have ix : inc B (e x) = i+bit (B b (e x)) := by rw [inc_split,ib]; omega
  have jx : out B (e x) = j+bit (B (e x) b) := by rw [out_split,jb]; omega
  have sa : jointSupport A (i+bit (A a x)) (j+bit (A x a)) := ⟨x,ia,ja⟩
  have sb : jointSupport A (i+bit (B b (e x))) (j+bit (B (e x) b)) := (h _ _).mpr ⟨e x,ix,jx⟩
  have asymA : A a x → ¬ A x a := by
    intro hi ho
    exact wa.transGen.irrefl.irrefl a ((Relation.TransGen.single hi).trans (Relation.TransGen.single ho))
  have asymB : B b (e x) → ¬ B (e x) b := by
    intro hi ho
    exact wb.transGen.irrefl.irrefl b ((Relation.TransGen.single hi).trans (Relation.TransGen.single ho))
  have rule := sep i j
  by_cases a1 : A a x <;> by_cases a2 : A x a <;> by_cases b1 : B b (e x) <;> by_cases b2 : B (e x) b <;>
    simp_all [bit]

theorem joint_separated_deck {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (sep : jointSeparated A)
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) : Iso A B := by
  have js := support_joint A B (same_jhist hn A B wa wb deck)
  obtain ⟨m,hm⟩ := deck
  let a : Fin n := ⟨0,by omega⟩
  let b := m a
  obtain ⟨e,he⟩ := hm a
  have hh (x : Rest a) := decode_joint A B wa wb a b e he js sep x
  let t : Fin n ≃ Fin n := (ins a).symm.trans (e.optionCongr.trans (ins b))
  refine ⟨t, fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (ins a).surjective x
  obtain ⟨y,rfl⟩ := (ins a).surjective y
  have eq (x : Option (Rest a)) : t (ins a x) = ins b (e.optionCongr x) := by simp [t]
  rw [eq,eq]
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false (wa.irrefl.irrefl a) (wb.irrefl.irrefl b)
    | some y => exact (hh y).1
  | some x =>
    cases y with
    | none => exact (hh x).2
    | some y => exact he x y

end
end GapDeck

namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

-- Only incoming-coordinate adjacency is forbidden, not the outgoing
-- adjacency nor anti-diagonal ambiguity. Both marginal spectra can have
-- consecutive values. A card identified as a source deletion needs only
-- this one-sided pair separation.
def jointInSep (A : Rel V) :=
  ∀ i j, jointSupport A i j → ¬ jointSupport A (i+1) j

theorem decode_joint_source (A : Rel V) (B : Rel W) (a : V) (b : W)
    (ha : inc A a=0) (hb : inc B b=0)
    (e : Rest a ≃ Rest b) (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (h : ∀ i j, jointSupport A i j ↔ jointSupport B i j)
    (sep : jointInSep A) (x : Rest a) : A a x ↔ B b (e x) := by
  let i := inc (cardRel A a) x
  let j := out (cardRel A a) x
  have ib : inc (cardRel B b) (e x)=i := (inc_iso _ _ e he x).symm
  have jb : out (cardRel B b) (e x)=j :=
    (inc_iso (Function.swap (cardRel A a)) (Function.swap (cardRel B b)) e (fun x y => he y x) x).symm
  have ia : inc A x = i+bit (A a x) := by rw [inc_split]; omega
  have ja : out A x = j := by
    rw [out_split]
    simp [bit,(inc_zero A a).1 ha (x : V),j]
  have ix : inc B (e x) = i+bit (B b (e x)) := by rw [inc_split,ib]; omega
  have jx : out B (e x)=j := by
    rw [out_split,jb]
    simp [bit,(inc_zero B b).1 hb (e x : W)]
  have sa : jointSupport A (i+bit (A a x)) j := ⟨x,ia,ja⟩
  have sb : jointSupport A (i+bit (B b (e x))) j :=
    (h _ _).mpr ⟨e x,ix,jx⟩
  have rule := sep i j
  by_cases a1 : A a x <;> by_cases b1 : B b (e x) <;> simp_all [bit]

theorem joint_clean_source {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (a : Fin n) (ha : inc A a=0) (clean : boundary A a 0=0) (sep : jointInSep A)
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) : Iso A B := by
  have js := support_joint A B (same_jhist hn A B wa wb deck)
  have ih := same_hist (by omega) A B (fun v => wa.irrefl.irrefl v) (fun v => wb.irrefl.irrefl v) deck
  obtain ⟨m,hm⟩ := deck
  let b := m a
  obtain ⟨e,he⟩ := hm a
  obtain ⟨hb,_⟩ := boundary_iso A B a b e he ih ha clean
  have hh (x : Rest a) := decode_joint_source A B a b ha hb e he js sep x
  let t : Fin n ≃ Fin n := (ins a).symm.trans (e.optionCongr.trans (ins b))
  refine ⟨t, fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (ins a).surjective x
  obtain ⟨y,rfl⟩ := (ins a).surjective y
  have eq (x : Option (Rest a)) : t (ins a x) = ins b (e.optionCongr x) := by simp [t]
  rw [eq,eq]
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false (wa.irrefl.irrefl a) (wb.irrefl.irrefl b)
    | some y => exact hh y
  | some x =>
    cases y with
    | none => exact iff_of_false ((inc_zero A a).1 ha x) ((inc_zero B b).1 hb (e x))
    | some y => exact he x y

end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

def jcum (A : Rel V) (k l : ℕ) := ∑ x, z (inc A x ≤ k ∧ out A x = l)
def jboundary (A : Rel V) (a : V) (k l : ℕ) :=
  ∑ x : Rest a, z (inc (cardRel A a) x = k ∧ out (cardRel A a) x = l ∧ A a x)

theorem jcum_hist (A : Rel V) (B : Rel W) (h : ∀ i j, jhist A i j = jhist B i j) :
    ∀ k l, jcum A k l = jcum B k l := by
  have jstep (G : Rel V) (k l : ℕ) : jcum G (k+1) l = jcum G k l + jhist G (k+1) l := by
    unfold jcum jhist
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : out G x = l
    · simp only [h,and_true]
      by_cases q : inc G x ≤ k
      · have q1 : inc G x ≤ k+1 := by omega
        have q2 : inc G x ≠ k+1 := by omega
        simp [z,q,q1,q2]
      · by_cases eq : inc G x=k+1
        · simp [eq,z]
        · have q1 : ¬ inc G x ≤ k+1 := by omega
          simp [z,q,eq,q1]
    · simp [z,h]
  -- Use an explicit polymorphic helper instead of changing universes.
  have jstep' (G : Rel W) (k l : ℕ) : jcum G (k+1) l = jcum G k l + jhist G (k+1) l := by
    unfold jcum jhist
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : out G x = l
    · simp only [h,and_true]
      by_cases q : inc G x ≤ k
      · have q1 : inc G x ≤ k+1 := by omega
        have q2 : inc G x ≠ k+1 := by omega
        simp [z,q,q1,q2]
      · by_cases eq : inc G x=k+1
        · simp [eq,z]
        · have q1 : ¬ inc G x ≤ k+1 := by omega
          simp [z,q,eq,q1]
    · simp [z,h]
  intro k l
  induction k with
  | zero => simpa [jcum,jhist] using h 0 l
  | succ k ih => rw [jstep,jstep',ih,h]

theorem jcum_card (A : Rel V) (a : V) (ha : inc A a=0) (k l : ℕ) :
    jcum (cardRel A a) k l =
      jcum A k l - z (out A a=l) + jboundary A a k l := by
  unfold jcum jboundary
  rw [split (fun x => z (inc A x ≤ k ∧ out A x=l)) a,ha]
  simp only [Nat.zero_le,true_and,add_sub_cancel_left]
  ring_nf
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [inc_split A a x,out_split A a x]
  have no := (inc_zero A a).1 ha (x : V)
  simp only [bit,no,if_false,zero_add]
  by_cases outEq : out (cardRel A a) x=l
  · simp only [outEq,true_and,and_true]
    by_cases e : A a x
    · simp only [e,if_true,and_true]
      by_cases h : inc (cardRel A a) x < k
      · have q : inc (cardRel A a) x ≤ k := by omega
        have q' : 1+inc (cardRel A a) x ≤ k := by omega
        have ne : inc (cardRel A a) x ≠ k := by omega
        simp [z,q,q',ne]
      · by_cases eq : inc (cardRel A a) x=k
        · simp [z,eq]
        · have q : ¬ inc (cardRel A a) x ≤ k := by omega
          have q' : ¬ 1+inc (cardRel A a) x ≤ k := by omega
          simp [z,q,q',eq]
    · simp [z,e]
  · simp [z,outEq]


theorem outHist_card (A : Rel V) (a : V) (ha : inc A a=0) (l : ℕ) :
    hist (Function.swap A) l =
      z (out A a=l) + hist (Function.swap (cardRel A a)) l := by
  unfold hist
  rw [split _ a]
  congr 1
  apply sum_congr rfl
  intro x _
  have hx := (inc_zero A a).1 ha (x : V)
  change z (out A x=l) = z (out (cardRel A a) x=l)
  rw [out_split]
  simp [bit,hx]

theorem same_jboundary
    (A : Rel V) (B : Rel W) (a : V) (b : W) (ha : inc A a=0) (hb : inc B b=0)
    (e : Rest a ≃ Rest b) (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (hj : ∀ i j, jhist A i j = jhist B i j)
    (ho : ∀ l, hist (Function.swap A) l = hist (Function.swap B) l) :
    ∀ k l, jboundary A a k l = jboundary B b k l := by
  have fullcum := jcum_hist A B hj
  have cardcum := jcum_hist _ _ (jhist_iso _ _ e he)
  have hc := hist_iso (Function.swap (cardRel A a)) (Function.swap (cardRel B b)) e (fun x y => he y x)
  intro k l
  have oh := ho l
  rw [outHist_card A a ha,outHist_card B b hb,hc] at oh
  have h := cardcum k l
  rw [jcum_card A a ha,jcum_card B b hb,fullcum] at h
  omega

theorem restore_pair_fibres (g h : V → ℕ) (p q : V → Prop)
    (mono : ∀ x y, g x = g y → h x = h y → (p x ↔ p y))
    (counts : ∀ k l, (∑ x, z (g x = k ∧ h x = l ∧ p x)) =
                            ∑ x, z (g x = k ∧ h x = l ∧ q x)) :
    ∀ x, p x ↔ q x := by
  intro x
  by_cases hp : p x
  · refine iff_of_true hp ?_
    by_contra hq
    have le (y : V) : z (g y = g x ∧ h y=h x ∧ q y) ≤ z (g y = g x ∧ h y=h x ∧ p y) := by
      by_cases hg : g y = g x
      · by_cases hh : h y = h x
        · have hy := (mono y x hg hh).2 hp
          by_cases qy : q y <;> simp [z,hg,hh,hy,qy]
        · simp [z,hh]
      · simp [z,hg]
    have lt : z (g x = g x ∧ h x=h x ∧ q x) < z (g x = g x ∧ h x=h x ∧ p x) := by simp [z,hq,hp]
    have hs := sum_lt_sum (s:=univ) (fun y _ => le y) ⟨x,mem_univ _,lt⟩
    rw [counts (g x) (h x)] at hs
    omega
  · refine iff_of_false hp ?_
    intro hq
    have le (y : V) : z (g y = g x ∧ h y=h x ∧ p y) ≤ z (g y = g x ∧ h y=h x ∧ q y) := by
      by_cases hg : g y = g x
      · by_cases hh : h y = h x
        · have hy : ¬ p y := fun v => hp ((mono y x hg hh).1 v)
          by_cases qy : q y <;> simp [z,hg,hh,hy,qy]
        · simp [z,hh]
      · simp [z,hg]
    have lt : z (g x = g x ∧ h x=h x ∧ p x) < z (g x = g x ∧ h x=h x ∧ q x) := by simp [z,hq,hp]
    have hs := sum_lt_sum (s:=univ) (fun y _ => le y) ⟨x,mem_univ _,lt⟩
    rw [counts (g x) (h x)] at hs
    omega

theorem restore_pair_out (A : Rel V) (B : Rel W) (a : V) (b : W) (e : Rest a ≃ Rest b)
    (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (uniform : ∀ x y : Rest a,
      inc (cardRel A a) x = inc (cardRel A a) y →
      out (cardRel A a) x = out (cardRel A a) y →
      (A a x ↔ A a y))
    (hk : ∀ k l, jboundary A a k l = jboundary B b k l) :
    ∀ x : Rest a, A a x ↔ B b (e x) := by
  have hmatch := restore_pair_fibres (inc (cardRel A a)) (out (cardRel A a))
    (fun x => A a x) (fun x => B b (e x)) uniform
  apply hmatch
  intro k l
  calc
      _ = jboundary B b k l := hk k l
      _ = ∑ x : Rest a, z (inc (cardRel B b) (e x) = k ∧ out (cardRel B b) (e x)=l ∧ B b (e x)) :=
        (e.sum_comp (fun y : Rest b => z (inc (cardRel B b) y = k ∧ out (cardRel B b) y=l ∧ B b (y : W)))).symm
      _ = _ := sum_congr rfl fun x _ => by
        rw [inc_iso _ _ e he]
        have h := inc_iso (Function.swap (cardRel A a)) (Function.swap (cardRel B b)) e (fun x y => he y x) x
        exact congrArg (fun v => z (inc (cardRel B b) (e x)=k ∧ v=l ∧ B b (e x))) h.symm

-- No spectral separation assumption at all: source-neighbour marks must
-- only be constant on each joint degree class in the deletion card.
theorem joint_fibre_source {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (a : Fin n) (ha : inc A a=0) (clean : boundary A a 0=0)
    (uniform : ∀ x y : Rest a,
      inc (cardRel A a) x = inc (cardRel A a) y →
      out (cardRel A a) x = out (cardRel A a) y → (A a x ↔ A a y))
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) : Iso A B := by
  have js := same_jhist hn A B wa wb deck
  have ih := same_hist (by omega) A B (fun v => wa.irrefl.irrefl v) (fun v => wb.irrefl.irrefl v) deck
  obtain ⟨m,hm⟩ := deck
  have d : ∃ m : Equiv.Perm (Fin n), ∀ a, Iso (cardRel (Function.swap A) a) (cardRel (Function.swap B) (m a)) := by
    refine ⟨m,fun x => ?_⟩
    obtain ⟨e,he⟩ := hm x
    exact ⟨e,fun x y => he y x⟩
  have oh := same_hist (by omega) (Function.swap A) (Function.swap B)
    (fun v => wa.irrefl.irrefl v) (fun v => wb.irrefl.irrefl v) d
  let b := m a
  obtain ⟨e,he⟩ := hm a
  obtain ⟨hb,_⟩ := boundary_iso A B a b e he ih ha clean
  have hbound := same_jboundary A B a b ha hb e he js oh
  have changeF (F G : Fintype (Rest a)) (x : Rest a) :
      @inc _ F (cardRel A a) x = @inc _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  have changeO (F G : Fintype (Rest a)) (x : Rest a) :
      @out _ F (cardRel A a) x = @out _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  have hh := restore_pair_out A B a b e he
    (fun x y h1 h2 => uniform x y ((changeF _ _ x).trans (h1.trans (changeF _ _ y)))
      ((changeO _ _ x).trans (h2.trans (changeO _ _ y)))) hbound
  let t : Fin n ≃ Fin n := (ins a).symm.trans (e.optionCongr.trans (ins b))
  refine ⟨t, fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (ins a).surjective x
  obtain ⟨y,rfl⟩ := (ins a).surjective y
  have eq (x : Option (Rest a)) : t (ins a x) = ins b (e.optionCongr x) := by simp [t]
  rw [eq,eq]
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false (wa.irrefl.irrefl a) (wb.irrefl.irrefl b)
    | some y => exact hh y
  | some x =>
    cases y with
    | none => exact iff_of_false ((inc_zero A a).1 ha x) ((inc_zero B b).1 hb (e x))
    | some y => exact he x y

end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

theorem z_card (p : V → Prop) : (∑ x, z (p x)) = (Fintype.card {x // p x} : ℤ) := by
  rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  push_cast
  unfold z
  apply sum_congr rfl
  intro x _
  split <;> simp_all

theorem marked_align (g h : V → ℕ) (p q : V → Prop)
    (counts : ∀ i j, (∑ x, z (g x=i ∧ h x=j ∧ p x)) =
                            ∑ x, z (g x=i ∧ h x=j ∧ q x)) :
    ∃ e : V ≃ V, ∀ x, g (e x)=g x ∧ h (e x)=h x ∧ (p x ↔ q (e x)) := by
  let f (x : V) : ℕ×ℕ×Bool := (g x,h x,decide (p x))
  let k (x : V) : ℕ×ℕ×Bool := (g x,h x,decide (q x))
  have negcounts (i j : ℕ) : (∑ x, z (g x=i ∧ h x=j ∧ ¬ p x)) =
                            ∑ x, z (g x=i ∧ h x=j ∧ ¬ q x) := by
    have split (t : V → Prop) : (∑ x, z (g x=i ∧ h x=j)) =
      (∑ x, z (g x=i ∧ h x=j ∧ t x)) + ∑ x, z (g x=i ∧ h x=j ∧ ¬ t x) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro x _
      by_cases a : g x=i <;> by_cases b : h x=j <;> by_cases c : t x <;> simp [z,a,b,c]
    have p1 := split p
    have q1 := split q
    have h1 := counts i j
    omega
  have cardEq (l : ℕ×ℕ×Bool) :
      Fintype.card {x // f x=l} = Fintype.card {x // k x=l} := by
    rcases l with ⟨i,j,b⟩
    have pos := counts i j
    have neg := negcounts i j
    have ftrue (x : V) : f x=(i,j,true) ↔ g x=i ∧ h x=j ∧ p x := by simp [f]
    have ktrue (x : V) : k x=(i,j,true) ↔ g x=i ∧ h x=j ∧ q x := by simp [k]
    have ffalse (x : V) : f x=(i,j,false) ↔ g x=i ∧ h x=j ∧ ¬p x := by simp [f]
    have kfalse (x : V) : k x=(i,j,false) ↔ g x=i ∧ h x=j ∧ ¬q x := by simp [k]
    cases b
    · have eq : (∑ x, z (f x=(i,j,false))) = ∑ x, z (k x=(i,j,false)) := by
        simpa only [ffalse,kfalse] using neg
      rw [z_card,z_card] at eq
      have instEq (X : Type) (F G : Fintype X) : @Fintype.card X F = @Fintype.card X G := by rw [Subsingleton.elim F G]
      exact (instEq _ _ _).trans ((Int.ofNat.inj eq).trans (instEq _ _ _))
    · have eq : (∑ x, z (f x=(i,j,true))) = ∑ x, z (k x=(i,j,true)) := by
        simpa only [ftrue,ktrue] using pos
      rw [z_card,z_card] at eq
      have instEq (X : Type) (F G : Fintype X) : @Fintype.card X F = @Fintype.card X G := by rw [Subsingleton.elim F G]
      exact (instEq _ _ _).trans ((Int.ofNat.inj eq).trans (instEq _ _ _))
  let family (l : ℕ×ℕ×Bool) : {x // f x=l} ≃ {x // k x=l} := Fintype.equivOfCardEq (cardEq l)
  let e := Equiv.ofFiberEquiv family
  refine ⟨e,fun x => ?_⟩
  have eq := Equiv.ofFiberEquiv_map family x
  change (g (e x),h (e x),decide (q (e x))) = (g x,h x,decide (p x)) at eq
  simpa [eq_comm] using eq

theorem restore_twin_out (A : Rel V) (B : Rel W) (a : V) (b : W) (e : Rest a ≃ Rest b)
    (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (twins : ∀ x y : Rest a,
      inc (cardRel A a) x = inc (cardRel A a) y →
      out (cardRel A a) x = out (cardRel A a) y →
      ∀ z : Rest a, (cardRel A a x z ↔ cardRel A a y z) ∧ (cardRel A a z x ↔ cardRel A a z y))
    (hk : ∀ i j, jboundary A a i j = jboundary B b i j) :
    ∃ t : Rest a ≃ Rest b, (∀ x y, cardRel A a x y ↔ cardRel B b (t x) (t y)) ∧
                           ∀ x : Rest a, A a x ↔ B b (t x) := by
  have counts (i j : ℕ) :
    (∑ x : Rest a, z (inc (cardRel A a) x=i ∧ out (cardRel A a) x=j ∧ A a x)) =
    ∑ x : Rest a, z (inc (cardRel A a) x=i ∧ out (cardRel A a) x=j ∧ B b (e x)) := by
    calc
      _ = jboundary B b i j := hk i j
      _ = ∑ x : Rest a, z (inc (cardRel B b) (e x)=i ∧ out (cardRel B b) (e x)=j ∧ B b (e x)) :=
        (e.sum_comp (fun y : Rest b => z (inc (cardRel B b) y=i ∧ out (cardRel B b) y=j ∧ B b (y : W)))).symm
      _ = _ := sum_congr rfl fun x _ => by
        rw [inc_iso _ _ e he]
        have h := inc_iso (Function.swap (cardRel A a)) (Function.swap (cardRel B b)) e (fun x y => he y x) x
        exact congrArg (fun v => z (inc (cardRel B b) (e x)=i ∧ v=j ∧ B b (e x))) h.symm
  obtain ⟨p,hp⟩ := marked_align (inc (cardRel A a)) (out (cardRel A a)) (fun x => A a x) (fun x => B b (e x)) counts
  refine ⟨p.trans e,fun x y => ?_,fun x => (hp x).2.2⟩
  have hx := twins (p x) x (hp x).1 (hp x).2.1
  have hy := twins (p y) y (hp y).1 (hp y).2.1
  exact ((hx y).1.symm.trans (hy (p x)).2.symm).trans (he (p x) (p y))

theorem joint_twin_source {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (a : Fin n) (ha : inc A a=0) (clean : boundary A a 0=0)
    (twins : ∀ x y : Rest a,
      inc (cardRel A a) x = inc (cardRel A a) y →
      out (cardRel A a) x = out (cardRel A a) y →
      ∀ z : Rest a, (cardRel A a x z ↔ cardRel A a y z) ∧ (cardRel A a z x ↔ cardRel A a z y))
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) : Iso A B := by
  have js := same_jhist hn A B wa wb deck
  have ih := same_hist (by omega) A B (fun v => wa.irrefl.irrefl v) (fun v => wb.irrefl.irrefl v) deck
  obtain ⟨m,hm⟩ := deck
  have d : ∃ m : Equiv.Perm (Fin n), ∀ a, Iso (cardRel (Function.swap A) a) (cardRel (Function.swap B) (m a)) := by
    refine ⟨m,fun x => ?_⟩
    obtain ⟨e,he⟩ := hm x
    exact ⟨e,fun x y => he y x⟩
  have oh := same_hist (by omega) (Function.swap A) (Function.swap B)
    (fun v => wa.irrefl.irrefl v) (fun v => wb.irrefl.irrefl v) d
  let b := m a
  obtain ⟨e,he⟩ := hm a
  obtain ⟨hb,_⟩ := boundary_iso A B a b e he ih ha clean
  have hbound := same_jboundary A B a b ha hb e he js oh
  have changeF (F G : Fintype (Rest a)) (x : Rest a) :
      @inc _ F (cardRel A a) x = @inc _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  have changeO (F G : Fintype (Rest a)) (x : Rest a) :
      @out _ F (cardRel A a) x = @out _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  obtain ⟨p,hp,hh⟩ := restore_twin_out A B a b e he
    (fun x y h1 h2 => twins x y ((changeF _ _ x).trans (h1.trans (changeF _ _ y)))
      ((changeO _ _ x).trans (h2.trans (changeO _ _ y)))) hbound
  let t : Fin n ≃ Fin n := (ins a).symm.trans (p.optionCongr.trans (ins b))
  refine ⟨t, fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (ins a).surjective x
  obtain ⟨y,rfl⟩ := (ins a).surjective y
  have eq (x : Option (Rest a)) : t (ins a x) = ins b (p.optionCongr x) := by simp [t]
  rw [eq,eq]
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false (wa.irrefl.irrefl a) (wb.irrefl.irrefl b)
    | some y => exact hh y
  | some x =>
    cases y with
    | none => exact iff_of_false ((inc_zero A a).1 ha x) ((inc_zero B b).1 hb (p x))
    | some y => exact hp x y

end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

theorem out_remaining (A : Rel V) (na : ∀ x, ¬ A x x) (a : V) :
    out A a = ∑ x : Rest a, bit (A a x) := by
  unfold out inc
  rw [split _ a]
  simp [Function.swap,bit,na]

theorem loss_eq (A : Rel V) (na : ∀ x, ¬ A x x) (a : V) :
    edges A = inc A a + edges (cardRel A a) + out A a := by
  have h := score_eq A a
  unfold sourceScore at h
  rw [←out_remaining A na a] at h
  omega

theorem total_out (A : Rel V) : (∑ a, out A a) = edges A := by
  change (∑ a, ∑ x, bit (A a x)) = ∑ x, ∑ a, bit (A a x)
  rw [sum_comm]

def cardEdgeSum (A : Rel V) := ∑ a, edges (cardRel A a)

theorem deck_edges (A : Rel V) (na : ∀ x, ¬ A x x) :
    Fintype.card V * edges A = 2*edges A + cardEdgeSum A := by
  unfold cardEdgeSum
  calc
      _ = ∑ a : V, edges A := by simp
      _ = ∑ a, (inc A a + edges (cardRel A a) + out A a) :=
        sum_congr rfl fun a _ => loss_eq A na a
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,total_out]
        change edges A + _ + edges A = _
        omega

theorem cardEdgeSum_iso (A : Rel V) (B : Rel W) (m : V ≃ W)
    (cards : ∀ a, Iso (cardRel A a) (cardRel B (m a))) :
    cardEdgeSum A = cardEdgeSum B := by
  unfold cardEdgeSum
  rw [←m.sum_comp (fun b => edges (cardRel B b))]
  apply sum_congr rfl
  intro a _
  obtain ⟨e,he⟩ := cards a
  exact edge_iso _ _ e he

theorem same_edges {n : ℕ} (hn : 3 ≤ n) (A B : Rel (Fin n))
    (na : ∀ x, ¬ A x x) (nb : ∀ x, ¬ B x x)
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) :
    edges A = edges B := by
  obtain ⟨m,hm⟩ := deck
  have hc := cardEdgeSum_iso A B m hm
  have h1 := deck_edges A na
  have h2 := deck_edges B nb
  rw [Fintype.card_fin,hc] at h1
  rw [Fintype.card_fin] at h2
  have h3 : (n-2) * edges A = (n-2) * edges B := by
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) h3

theorem total_loss_iso (A : Rel V) (B : Rel W)
    (na : ∀ x, ¬ A x x) (nb : ∀ x, ¬ B x x)
    (a : V) (b : W) (e : Rest a ≃ Rest b)
    (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (h : edges A = edges B) : inc A a + out A a = inc B b + out B b := by
  have ca := loss_eq A na a
  have cb := loss_eq B nb b
  have gc := edge_iso _ _ e he
  omega

theorem source_degree_match (A : Rel V) (B : Rel W)
    (a : V) (b : W) (ha : inc A a=0)
    (h : ∀ i j, jointSupport A i j ↔ jointSupport B i j)
    (total : inc A a + out A a = inc B b + out B b)
    (pure : ∀ x, inc A x + out A x = out A a → inc A x=0) :
    inc B b=0 := by
  obtain ⟨x,hi,ho⟩ := (h (inc B b) (out B b)).mpr ⟨b,rfl,rfl⟩
  have hsum : inc A x + out A x = out A a := by omega
  rw [←hi]
  exact pure x hsum

-- Stronger source recognition: a fake non-source deletion of total degree d
-- would have predecessors of EVERY outdegree in {out(b)+1,...,d}.
theorem source_chain_match (A : Rel V) (B : Rel W)
    (a : V) (b : W) (ha : inc A a=0)
    (e : Rest a ≃ Rest b) (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (hj : ∀ i j, jointSupport A i j ↔ jointSupport B i j)
    (oh : ∀ k, hist (Function.swap A) k = hist (Function.swap B) k)
    (total : inc A a + out A a = inc B b + out B b)
    (gap : ∀ x, inc A x + out A x = out A a → inc A x≠0 →
       ∃ k, out A x < k ∧ k ≤ out A a ∧ ∀ y, out A y ≠ k) :
    inc B b=0 := by
  by_contra hb
  obtain ⟨x,hi,ho⟩ := (hj (inc B b) (out B b)).mpr ⟨b,rfl,rfl⟩
  have hs : inc A x + out A x = out A a := by omega
  obtain ⟨k,hk1,hk2,nonek⟩ := gap x hs (by omega)
  let l := k-1
  have la : ¬ out A a ≤ l := by dsimp [l]; omega
  have lb : out B b ≤ l := by dsimp [l]; omega
  have hnone : ∀ y : W, out B y ≠ k := by
    intro y hy
    obtain ⟨u,_,hu⟩ := (hj (inc B y) k).mpr ⟨y,rfl,hy⟩
    exact nonek u hu
  have za : boundary (Function.swap A) a l=0 := by
    apply sum_eq_zero
    intro y _
    have no := (inc_zero A a).1 ha (y : V)
    simp [z,Function.swap,no]
  have zb : boundary (Function.swap B) b l=0 := by
    unfold boundary
    apply sum_eq_zero
    intro y _
    have no : ¬ (inc (cardRel (Function.swap B) b) y=l ∧ Function.swap B b y) := by
      intro hx
      have hh := inc_split (Function.swap B) b y
      rw [hx.1] at hh
      simp only [bit,hx.2,if_true] at hh
      apply hnone y
      change out B (y : W) = 1+l at hh
      omega
    unfold z
    exact if_neg no
  have full := cum_from_hist (Function.swap A) (Function.swap B) oh l
  have card := cum_from_hist (cardRel (Function.swap A) a) (cardRel (Function.swap B) b)
    (hist_iso _ _ e (fun x y => he y x)) l
  rw [cum_card,cum_card,za,zb,full] at card
  change _ - z (out A a ≤ l) + 0 = _ - z (out B b ≤ l) + 0 at card
  simp [z,la,lb] at card
  omega

theorem source_recognized_from_deck {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (a : Fin n) (ha : inc A a=0)
    (gap : ∀ x, inc A x + out A x = out A a → inc A x≠0 →
       ∃ k, out A x < k ∧ k ≤ out A a ∧ ∀ y, out A y ≠ k)
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) :
    ∃ b : Fin n, inc B b=0 ∧ ∃ e : Rest a ≃ Rest b,
       (∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y)) ∧
       ∀ k l, jboundary A a k l = jboundary B b k l := by
  have js := same_jhist hn A B wa wb deck
  have supp := support_joint A B js
  have na := fun v => wa.irrefl.irrefl v
  have nb := fun v => wb.irrefl.irrefl v
  have edge := same_edges (by omega : 3 ≤ n) A B na nb deck
  obtain ⟨m,hm⟩ := deck
  have d : ∃ m : Equiv.Perm (Fin n), ∀ a, Iso (cardRel (Function.swap A) a) (cardRel (Function.swap B) (m a)) := by
    refine ⟨m,fun x => ?_⟩
    obtain ⟨e,he⟩ := hm x
    exact ⟨e,fun x y => he y x⟩
  have oh := same_hist (by omega) (Function.swap A) (Function.swap B) na nb d
  let b := m a
  obtain ⟨e,he⟩ := hm a
  have total := total_loss_iso A B na nb a b e he edge
  have hb := source_chain_match A B a b ha e he supp oh total gap
  exact ⟨b,hb,e,he,same_jboundary A B a b ha hb e he js oh⟩

theorem chain_fibre_source {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (a : Fin n) (ha : inc A a=0)
    (gap : ∀ x, inc A x + out A x = out A a → inc A x≠0 →
       ∃ k, out A x < k ∧ k ≤ out A a ∧ ∀ y, out A y ≠ k)
    (uniform : ∀ x y : Rest a,
      inc (cardRel A a) x = inc (cardRel A a) y →
      out (cardRel A a) x = out (cardRel A a) y → (A a x ↔ A a y))
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) : Iso A B := by
  obtain ⟨b,hb,e,he,hbound⟩ := source_recognized_from_deck hn A B wa wb a ha gap deck
  have changeF (F G : Fintype (Rest a)) (x : Rest a) :
      @inc _ F (cardRel A a) x = @inc _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  have changeO (F G : Fintype (Rest a)) (x : Rest a) :
      @out _ F (cardRel A a) x = @out _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  have hh := restore_pair_out A B a b e he
    (fun x y h1 h2 => uniform x y ((changeF _ _ x).trans (h1.trans (changeF _ _ y)))
      ((changeO _ _ x).trans (h2.trans (changeO _ _ y)))) hbound
  let t : Fin n ≃ Fin n := (ins a).symm.trans (e.optionCongr.trans (ins b))
  refine ⟨t, fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (ins a).surjective x
  obtain ⟨y,rfl⟩ := (ins a).surjective y
  have eq (x : Option (Rest a)) : t (ins a x) = ins b (e.optionCongr x) := by simp [t]
  rw [eq,eq]
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false (wa.irrefl.irrefl a) (wb.irrefl.irrefl b)
    | some y => exact hh y
  | some x =>
    cases y with
    | none => exact iff_of_false ((inc_zero A a).1 ha x) ((inc_zero B b).1 hb (e x))
    | some y => exact he x y

theorem chain_twin_source {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (a : Fin n) (ha : inc A a=0)
    (gap : ∀ x, inc A x + out A x = out A a → inc A x≠0 →
       ∃ k, out A x < k ∧ k ≤ out A a ∧ ∀ y, out A y ≠ k)
    (twins : ∀ x y : Rest a,
      inc (cardRel A a) x = inc (cardRel A a) y →
      out (cardRel A a) x = out (cardRel A a) y →
      ∀ z : Rest a, (cardRel A a x z ↔ cardRel A a y z) ∧ (cardRel A a z x ↔ cardRel A a z y))
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) : Iso A B := by
  obtain ⟨b,hb,e,he,hbound⟩ := source_recognized_from_deck hn A B wa wb a ha gap deck
  have changeF (F G : Fintype (Rest a)) (x : Rest a) :
      @inc _ F (cardRel A a) x = @inc _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  have changeO (F G : Fintype (Rest a)) (x : Rest a) :
      @out _ F (cardRel A a) x = @out _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  obtain ⟨p,hp,hh⟩ := restore_twin_out A B a b e he
    (fun x y h1 h2 => twins x y ((changeF _ _ x).trans (h1.trans (changeF _ _ y)))
      ((changeO _ _ x).trans (h2.trans (changeO _ _ y)))) hbound
  let t : Fin n ≃ Fin n := (ins a).symm.trans (p.optionCongr.trans (ins b))
  refine ⟨t, fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (ins a).surjective x
  obtain ⟨y,rfl⟩ := (ins a).surjective y
  have eq (x : Option (Rest a)) : t (ins a x) = ins b (p.optionCongr x) := by simp [t]
  rw [eq,eq]
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false (wa.irrefl.irrefl a) (wb.irrefl.irrefl b)
    | some y => exact hh y
  | some x =>
    cases y with
    | none => exact iff_of_false ((inc_zero A a).1 ha x) ((inc_zero B b).1 hb (p x))
    | some y => exact hp x y

end
end GapDeck
namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

def moment2 (A : Rel V) : ℤ := ∑ x, (inc A x : ℤ)*(out A x : ℤ)

theorem weighted_joint {n : ℕ} (A : Rel (Fin n)) (w : ℕ → ℕ → ℤ)
    (bound : ∀ x, inc A x < n ∧ out A x < n) :
    (∑ x, w (inc A x) (out A x)) =
    ∑ i ∈ range n, ∑ j ∈ range n, w i j * jhist A i j := by
  unfold jhist
  simp_rw [mul_sum]
  have point (x : Fin n) : w (inc A x) (out A x) =
      ∑ i ∈ range n, ∑ j ∈ range n, w i j * z (inc A x=i ∧ out A x=j) := by
    have h (i : ℕ) : (∑ j ∈ range n, w i j * z (inc A x=i ∧ out A x=j)) =
        if inc A x=i then w i (out A x) else 0 := by
      by_cases hi : inc A x=i
      · simp [z,hi,mul_ite,sum_ite_eq,mem_range.mpr (bound x).2]
      · simp [z,hi]
    simp_rw [h]
    rw [sum_ite_eq]
    simp [mem_range.mpr (bound x).1]
  calc
      _ = ∑ x : Fin n, ∑ i ∈ range n, ∑ j ∈ range n, w i j * z (inc A x=i ∧ out A x=j) :=
        sum_congr rfl fun x _ => point x
      _ = ∑ i ∈ range n, ∑ x : Fin n, ∑ j ∈ range n, w i j * z (inc A x=i ∧ out A x=j) := sum_comm
      _ = _ := sum_congr rfl fun i _ => sum_comm

theorem same_moment2 {n : ℕ} (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (h : ∀ i j, jhist A i j = jhist B i j) :
    moment2 A = moment2 B := by
  have bound (G : Rel (Fin n)) (wg : WellFounded G) (x : Fin n) : inc G x < n ∧ out G x < n := by
    obtain ⟨e,he⟩ := topo_rank G wg
    have rb := rank_bounds G e he x
    have hx := (e x).isLt
    unfold out
    omega
  unfold moment2
  rw [weighted_joint A (fun i j => (i:ℤ)*j) (bound A wa),
      weighted_joint B (fun i j => (i:ℤ)*j) (bound B wb)]
  simp_rw [h]

theorem moment2_iso (A : Rel V) (B : Rel W) (e : V ≃ W)
    (he : ∀ x y, A x y ↔ B (e x) (e y)) :
    moment2 A = moment2 B := by
  unfold moment2
  rw [←e.sum_comp (fun y => (inc B y : ℤ)*(out B y : ℤ))]
  apply sum_congr rfl
  intro x _
  rw [inc_iso _ _ e he]
  exact congrArg (fun u : ℕ => (inc B (e x) : ℤ)*(u : ℤ))
    (inc_iso (Function.swap A) (Function.swap B) e (fun x y => he y x) x)

theorem moment2_loss (A : Rel V) (a : V) :
    (inc A a : ℤ)*(out A a : ℤ) ≤ moment2 A - moment2 (cardRel A a) := by
  unfold moment2
  rw [split _ a]
  have hsum : (∑ x : Rest a, (inc (cardRel A a) x : ℤ)*(out (cardRel A a) x : ℤ)) ≤
      ∑ x : Rest a, (inc A x : ℤ)*(out A x : ℤ) := by
    apply sum_le_sum
    intro x _
    have hi : inc (cardRel A a) x ≤ inc A x := by rw [inc_split]; omega
    have ho : out (cardRel A a) x ≤ out A x := by rw [out_split]; omega
    exact mul_le_mul (by exact_mod_cast hi) (by exact_mod_cast ho) (by positivity) (by positivity)
  omega

-- At a recognized source, the exact lost second moment consists only
-- of paths starting there; no hidden cross term is needed.
theorem moment2_source_loss (A : Rel V) (a : V) (ha : inc A a=0) :
    moment2 A - moment2 (cardRel A a) =
      ∑ x : Rest a, (bit (A a x) : ℤ)*(out (cardRel A a) x : ℤ) := by
  unfold moment2
  rw [split _ a]
  simp only [ha,Nat.cast_zero,zero_mul,zero_add]
  simp_rw [inc_split A a,out_split A a]
  have no (x : Rest a) : bit (A x a)=0 := by simp [bit,(inc_zero A a).1 ha x]
  simp_rw [no,Nat.zero_add,Nat.cast_add,add_mul,sum_add_distrib]
  omega

theorem source_moment_match (A : Rel V) (B : Rel W)
    (a : V) (b : W) (ha : inc A a=0)
    (e : Rest a ≃ Rest b) (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (hj : ∀ i j, jointSupport A i j ↔ jointSupport B i j)
    (p2 : moment2 A = moment2 B)
    (total : inc A a + out A a = inc B b + out B b)
    (strict : ∀ x, inc A x + out A x = out A a → inc A x≠0 →
       moment2 A - moment2 (cardRel A a) < (inc A x : ℤ)*(out A x : ℤ)) :
    inc B b=0 := by
  by_contra hb
  obtain ⟨x,hi,ho⟩ := (hj (inc B b) (out B b)).mpr ⟨b,rfl,rfl⟩
  have hx : inc A x + out A x = out A a := by omega
  have bad := strict x hx (by omega)
  rw [hi,ho,p2,moment2_iso _ _ e he] at bad
  exact (not_lt_of_ge (moment2_loss B b)) bad

theorem source_outgap_excludes (A : Rel V) (B : Rel W) (a : V) (b : W)
    (ha : inc A a=0) (e : Rest a ≃ Rest b)
    (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (oh : ∀ k, hist (Function.swap A) k = hist (Function.swap B) k)
    (k : ℕ) (hk1 : out B b < k) (hk2 : k ≤ out A a)
    (hnone : ∀ y : W, out B y ≠ k) : False := by
  let l := k-1
  have la : ¬ out A a ≤ l := by dsimp [l]; omega
  have lb : out B b ≤ l := by dsimp [l]; omega
  have za : boundary (Function.swap A) a l=0 := by
    apply sum_eq_zero
    intro y _
    have no := (inc_zero A a).1 ha (y : V)
    simp [z,Function.swap,no]
  have zb : boundary (Function.swap B) b l=0 := by
    unfold boundary
    apply sum_eq_zero
    intro y _
    have no : ¬ (inc (cardRel (Function.swap B) b) y=l ∧ Function.swap B b y) := by
      intro hx
      have hh := inc_split (Function.swap B) b y
      rw [hx.1] at hh
      simp only [bit,hx.2,if_true] at hh
      apply hnone y
      change out B (y : W) = 1+l at hh
      omega
    unfold z
    exact if_neg no
  have full := cum_from_hist (Function.swap A) (Function.swap B) oh l
  have card := cum_from_hist (cardRel (Function.swap A) a) (cardRel (Function.swap B) b)
    (hist_iso _ _ e (fun x y => he y x)) l
  rw [cum_card,cum_card,za,zb,full] at card
  change _ - z (out A a ≤ l) + 0 = _ - z (out B b ≤ l) + 0 at card
  simp [z,la,lb] at card
  omega

theorem source_moment_excludes (A : Rel V) (B : Rel W) (a : V) (b : W)
    (e : Rest a ≃ Rest b) (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (p2 : moment2 A = moment2 B)
    (small : moment2 A - moment2 (cardRel A a) < (inc B b : ℤ)*(out B b : ℤ)) : False := by
  rw [p2,moment2_iso _ _ e he] at small
  exact (not_lt_of_ge (moment2_loss B b)) small

-- A deck-recognizable source can be certified either by the outdegree
-- chain obstruction, by the path-two loss obstruction, or both.
theorem recognized_source_combined {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (a : Fin n) (ha : inc A a=0)
    (test : ∀ x, inc A x + out A x = out A a → inc A x≠0 →
       (∃ k, out A x < k ∧ k ≤ out A a ∧ ∀ y, out A y ≠ k) ∨
       moment2 A - moment2 (cardRel A a) < (inc A x : ℤ)*(out A x : ℤ))
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) :
    ∃ b : Fin n, inc B b=0 ∧ ∃ e : Rest a ≃ Rest b,
       (∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y)) ∧
       ∀ k l, jboundary A a k l = jboundary B b k l := by
  have js := same_jhist hn A B wa wb deck
  have supp := support_joint A B js
  have na := fun v => wa.irrefl.irrefl v
  have nb := fun v => wb.irrefl.irrefl v
  have edge := same_edges (by omega : 3 ≤ n) A B na nb deck
  have p2 := same_moment2 A B wa wb js
  obtain ⟨m,hm⟩ := deck
  have d : ∃ m : Equiv.Perm (Fin n), ∀ a, Iso (cardRel (Function.swap A) a) (cardRel (Function.swap B) (m a)) := by
    refine ⟨m,fun x => ?_⟩
    obtain ⟨e,he⟩ := hm x
    exact ⟨e,fun x y => he y x⟩
  have oh := same_hist (by omega) (Function.swap A) (Function.swap B) na nb d
  let b := m a
  obtain ⟨e,he⟩ := hm a
  have total := total_loss_iso A B na nb a b e he edge
  have hb : inc B b=0 := by
    by_contra hbad
    obtain ⟨x,hi,ho⟩ := (supp (inc B b) (out B b)).mpr ⟨b,rfl,rfl⟩
    have hx : inc A x + out A x = out A a := by omega
    rcases test x hx (by omega) with ⟨k,hk1,hk2,nonek⟩ | strict
    · have hnone : ∀ y : Fin n, out B y ≠ k := by
        intro y hy
        obtain ⟨u,_,hu⟩ := (supp (inc B y) k).mpr ⟨y,rfl,hy⟩
        exact nonek u hu
      exact source_outgap_excludes A B a b ha e he oh k (by omega) hk2 hnone
    · have hsmall : moment2 A - moment2 (cardRel A a) < (inc B b : ℤ)*(out B b : ℤ) := by
        simpa only [hi,ho] using strict
      have lift (F G : Fintype (Rest a))
          (h : moment2 A - @moment2 _ F (cardRel A a) < (inc B b : ℤ)*(out B b : ℤ)) :
          moment2 A - @moment2 _ G (cardRel A a) < (inc B b : ℤ)*(out B b : ℤ) := by
        rw [←Subsingleton.elim F G]
        exact h
      exact source_moment_excludes A B a b e he p2 (lift _ _ hsmall)
  exact ⟨b,hb,e,he,same_jboundary A B a b ha hb e he js oh⟩

theorem combined_fibre_source {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (a : Fin n) (ha : inc A a=0)
    (test : ∀ x, inc A x + out A x = out A a → inc A x≠0 →
       (∃ k, out A x < k ∧ k ≤ out A a ∧ ∀ y, out A y ≠ k) ∨
       moment2 A - moment2 (cardRel A a) < (inc A x : ℤ)*(out A x : ℤ))
    (uniform : ∀ x y : Rest a,
      inc (cardRel A a) x = inc (cardRel A a) y →
      out (cardRel A a) x = out (cardRel A a) y → (A a x ↔ A a y))
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) : Iso A B := by
  obtain ⟨b,hb,e,he,hbound⟩ := recognized_source_combined hn A B wa wb a ha test deck
  have changeF (F G : Fintype (Rest a)) (x : Rest a) :
      @inc _ F (cardRel A a) x = @inc _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  have changeO (F G : Fintype (Rest a)) (x : Rest a) :
      @out _ F (cardRel A a) x = @out _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  have hh := restore_pair_out A B a b e he
    (fun x y h1 h2 => uniform x y ((changeF _ _ x).trans (h1.trans (changeF _ _ y)))
      ((changeO _ _ x).trans (h2.trans (changeO _ _ y)))) hbound
  let t : Fin n ≃ Fin n := (ins a).symm.trans (e.optionCongr.trans (ins b))
  refine ⟨t, fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (ins a).surjective x
  obtain ⟨y,rfl⟩ := (ins a).surjective y
  have eq (x : Option (Rest a)) : t (ins a x) = ins b (e.optionCongr x) := by simp [t]
  rw [eq,eq]
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false (wa.irrefl.irrefl a) (wb.irrefl.irrefl b)
    | some y => exact hh y
  | some x =>
    cases y with
    | none => exact iff_of_false ((inc_zero A a).1 ha x) ((inc_zero B b).1 hb (e x))
    | some y => exact he x y

theorem combined_twin_source {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (a : Fin n) (ha : inc A a=0)
    (test : ∀ x, inc A x + out A x = out A a → inc A x≠0 →
       (∃ k, out A x < k ∧ k ≤ out A a ∧ ∀ y, out A y ≠ k) ∨
       moment2 A - moment2 (cardRel A a) < (inc A x : ℤ)*(out A x : ℤ))
    (twins : ∀ x y : Rest a,
      inc (cardRel A a) x = inc (cardRel A a) y →
      out (cardRel A a) x = out (cardRel A a) y →
      ∀ z : Rest a, (cardRel A a x z ↔ cardRel A a y z) ∧ (cardRel A a z x ↔ cardRel A a z y))
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) : Iso A B := by
  obtain ⟨b,hb,e,he,hbound⟩ := recognized_source_combined hn A B wa wb a ha test deck
  have changeF (F G : Fintype (Rest a)) (x : Rest a) :
      @inc _ F (cardRel A a) x = @inc _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  have changeO (F G : Fintype (Rest a)) (x : Rest a) :
      @out _ F (cardRel A a) x = @out _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
  obtain ⟨p,hp,hh⟩ := restore_twin_out A B a b e he
    (fun x y h1 h2 => twins x y ((changeF _ _ x).trans (h1.trans (changeF _ _ y)))
      ((changeO _ _ x).trans (h2.trans (changeO _ _ y)))) hbound
  let t : Fin n ≃ Fin n := (ins a).symm.trans (p.optionCongr.trans (ins b))
  refine ⟨t, fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (ins a).surjective x
  obtain ⟨y,rfl⟩ := (ins a).surjective y
  have eq (x : Option (Rest a)) : t (ins a x) = ins b (p.optionCongr x) := by simp [t]
  rw [eq,eq]
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false (wa.irrefl.irrefl a) (wb.irrefl.irrefl b)
    | some y => exact hh y
  | some x =>
    cases y with
    | none => exact iff_of_false ((inc_zero A a).1 ha x) ((inc_zero B b).1 hb (p x))
    | some y => exact hp x y

end
end GapDeck

namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical

theorem compact_card_inc {V : Type} [Fintype V] (A : Rel V) (a : V) (x : Rest a) :
    inc (cardRel A a) x = Nat.card {u : V // u ≠ a ∧ A u x} := by
  have idg : inc (cardRel A a) x=Nat.card {u : Rest a // cardRel A a u x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [inc,bit,Finset.card_filter]
  rw [idg]
  apply Nat.card_congr
  exact ⟨fun u=>⟨u.1.1,u.1.2,u.2⟩,fun u=>⟨⟨u.1,u.2.1⟩,u.2.2⟩,fun _=>rfl,fun _=>rfl⟩

theorem compact_card_out {V : Type} [Fintype V] (A : Rel V) (a : V) (x : Rest a) :
    out (cardRel A a) x = Nat.card {u : V // u ≠ a ∧ A x u} := compact_card_inc (Function.swap A) a x

theorem compact_source_branch {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B) (a : Fin n)
    (h : let i := fun x => Nat.card {u : Fin n // A u x}
      let o := fun x => Nat.card {u : Fin n // A x u}
      let d := fun x => Nat.card {u : Fin n // u ≠ a ∧ A u x}
      let e := fun x => Nat.card {u : Fin n // u ≠ a ∧ A x u}
      i a = 0 ∧
      ((∀ x, A a x → d x ≠ 0) ∨ (∀ x, i x + o x = o a → i x ≠ 0 →
        ∃ k, o x < k ∧ k ≤ o a ∧ ∀ y, o y ≠ k)) ∧
      ((∀ x y, x ≠ a → y ≠ a → d x = d y → e x = e y → (A a x ↔ A a y)) ∨
       (∀ x y, x ≠ a → y ≠ a → d x = d y → e x = e y →
         ∀ z, z ≠ a → (A x z ↔ A y z) ∧ (A z x ↔ A z y))))
    (deck : OMA.S_mo_105613.HaveSameDeck A B) : Iso A B := by
  rcases h with ⟨ha,recog,marks⟩
  have idg (R : Rel (Fin n)) (x : Fin n) : inc R x = Nat.card {u : Fin n // R u x} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp only [inc,bit,Finset.card_filter]
  have odg (x : Fin n) : out A x=Nat.card {u : Fin n // A x u}:=idg (Function.swap A) x
  have ha' : inc A a=0:=by simpa only [idg] using ha
  have recog' : boundary A a 0=0 ∨
       ∀ x, inc A x + out A x = out A a → inc A x≠0 →
         (∃ k, out A x < k ∧ k ≤ out A a ∧ ∀ y, out A y ≠ k) ∨
         moment2 A - moment2 (cardRel A a) < (inc A x : ℤ)*(out A x : ℤ) := by
    rcases recog with clean|gap
    · left;unfold boundary;apply sum_eq_zero
      intro x _;unfold z;split
      next hx=>
        have h0 := (compact_card_inc A a x).symm.trans hx.1
        exact False.elim (clean x hx.2 h0)
      next=>rfl
    · right;intro x hx hn';left
      exact (by simpa only [odg] using gap x (by simpa only [idg,odg] using hx) (by simpa only [idg] using hn'))
  have ci (F : Fintype (Rest a)) (x : Rest a) : @inc _ F (cardRel A a) x = Nat.card {u : Fin n // u ≠ a ∧ A u x} := by
    have E (G : Fintype (Rest a)) : @inc _ F (cardRel A a) x = @inc _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
    exact (E _).trans (compact_card_inc A a x)
  have co (F : Fintype (Rest a)) (x : Rest a) : @out _ F (cardRel A a) x = Nat.card {u : Fin n // u ≠ a ∧ A x u} := by
    have E (G : Fintype (Rest a)) : @out _ F (cardRel A a) x = @out _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
    exact (E _).trans (compact_card_out A a x)
  have marks' : (∀ x y : Rest a,inc (cardRel A a) x=inc (cardRel A a) y → out (cardRel A a) x=out (cardRel A a) y → (A a x↔A a y)) ∨
      (∀ x y : Rest a,inc (cardRel A a) x=inc (cardRel A a) y → out (cardRel A a) x=out (cardRel A a) y →
        ∀ z : Rest a,(cardRel A a x z↔cardRel A a y z)∧(cardRel A a z x↔cardRel A a z y)) := by
    rcases marks with uniform|twins
    · left;intro x y hi ho
      exact uniform x y x.property y.property (((ci _ x).symm.trans hi).trans (ci _ y)) (((co _ x).symm.trans ho).trans (co _ y))
    · right;intro x y hi ho z
      exact twins x y x.property y.property (((ci _ x).symm.trans hi).trans (ci _ y)) (((co _ x).symm.trans ho).trans (co _ y)) z z.property
  rcases recog' with clean|gap <;> rcases marks' with uniform|twins
  · exact joint_fibre_source hn A B wa wb a ha' clean uniform deck
  · exact joint_twin_source hn A B wa wb a ha' clean twins deck
  · exact combined_fibre_source hn A B wa wb a ha' gap uniform deck
  · exact combined_twin_source hn A B wa wb a ha' gap twins deck

theorem compact_rev_wf {V : Type} [Fintype V] (A : Rel V) (wa : WellFounded A) : WellFounded (Function.swap A) := by
  let T := Function.swap (Relation.TransGen A)
  have : IsTrans V T := ⟨fun _ _ _ a b => b.trans a⟩
  have : Std.Irrefl T := ⟨fun x => wa.transGen.irrefl.irrefl x⟩
  exact Subrelation.wf (fun edge => Relation.TransGen.single edge : Subrelation (Function.swap A) T)
    (Finite.wellFounded_of_trans_of_irrefl T)
end
end GapDeck


namespace GapDeck
open scoped BigOperators
open Finset
noncomputable section
open Classical
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
theorem decode_joint_at (A : Rel V) (B : Rel W) (wa : WellFounded A) (wb : WellFounded B) (a : V) (b : W)
    (e : Rest a ≃ Rest b) (he : ∀ x y, cardRel A a x y ↔ cardRel B b (e x) (e y))
    (h : ∀ i j, jointSupport A i j ↔ jointSupport B i j) (x : Rest a)
    (i j : ℕ) (hi : inc (cardRel A a) x=i) (hj : out (cardRel A a) x=j)
    (sep : (jointSupport A i j → ¬ jointSupport A (i+1) j ∧ ¬ jointSupport A i (j+1)) ∧
             (jointSupport A (i+1) j → ¬ jointSupport A i (j+1))) :
    (A a x ↔ B b (e x)) ∧ (A x a ↔ B (e x) b) := by
  have ib : inc (cardRel B b) (e x)=i := (inc_iso _ _ e he x).symm.trans hi
  have jb : out (cardRel B b) (e x)=j :=
    ((inc_iso (Function.swap (cardRel A a)) (Function.swap (cardRel B b)) e (fun x y => he y x) x).symm).trans hj
  have ia : inc A x = i+bit (A a x) := by rw [inc_split,hi]; omega
  have ja : out A x = j+bit (A x a) := by rw [out_split,hj]; omega
  have ix : inc B (e x) = i+bit (B b (e x)) := by rw [inc_split,ib]; omega
  have jx : out B (e x) = j+bit (B (e x) b) := by rw [out_split,jb]; omega
  have sa : jointSupport A (i+bit (A a x)) (j+bit (A x a)) := ⟨x,ia,ja⟩
  have sb : jointSupport A (i+bit (B b (e x))) (j+bit (B (e x) b)) := (h _ _).mpr ⟨e x,ix,jx⟩
  have asymA : A a x → ¬ A x a := by
    intro hi ho
    exact wa.transGen.irrefl.irrefl a ((Relation.TransGen.single hi).trans (Relation.TransGen.single ho))
  have asymB : B b (e x) → ¬ B (e x) b := by
    intro hi ho
    exact wb.transGen.irrefl.irrefl b ((Relation.TransGen.single hi).trans (Relation.TransGen.single ho))
  by_cases a1 : A a x <;> by_cases a2 : A x a <;> by_cases b1 : B b (e x) <;> by_cases b2 : B (e x) b <;>
    simp_all [bit]

theorem joint_local_separated_deck {n : ℕ} (hn : 9 ≤ n) (A B : Rel (Fin n)) (wa : WellFounded A) (wb : WellFounded B)
    (a : Fin n) (sep : ∀ x : Rest a,
      let i := inc (cardRel A a) x
      let j := out (cardRel A a) x
      (jointSupport A i j → ¬ jointSupport A (i+1) j ∧ ¬ jointSupport A i (j+1)) ∧
        (jointSupport A (i+1) j → ¬ jointSupport A i (j+1)))
    (deck : ∃ m : Equiv.Perm (Fin n), ∀ v, Iso (cardRel A v) (cardRel B (m v))) : Iso A B := by
  have js := support_joint A B (same_jhist hn A B wa wb deck)
  obtain ⟨m,hm⟩ := deck
  let b := m a
  obtain ⟨e,he⟩ := hm a
  have hh (x : Rest a) : (A a x ↔ B b (e x)) ∧ (A x a ↔ B (e x) b) := by
    have EqI (F G : Fintype (Rest a)) : @inc _ F (cardRel A a) x=@inc _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
    have EqO (F G : Fintype (Rest a)) : @out _ F (cardRel A a) x=@out _ G (cardRel A a) x := by rw [Subsingleton.elim F G]
    exact decode_joint_at A B wa wb a b e he js x _ _ (EqI _ _) (EqO _ _) (sep x)
  let t : Fin n ≃ Fin n := (ins a).symm.trans (e.optionCongr.trans (ins b))
  refine ⟨t, fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := (ins a).surjective x
  obtain ⟨y,rfl⟩ := (ins a).surjective y
  have eq (x : Option (Rest a)) : t (ins a x) = ins b (e.optionCongr x) := by simp [t]
  rw [eq,eq]
  cases x with
  | none =>
    cases y with
    | none => exact iff_of_false (wa.irrefl.irrefl a) (wb.irrefl.irrefl b)
    | some y => exact (hh y).1
  | some x =>
    cases y with
    | none => exact (hh x).2
    | some y => exact he x y

end
end GapDeck

theorem OMA.solution : OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n hn A B wa wb h deck
  rcases h with loc|h
  · obtain ⟨a,hs⟩:=loc
    apply GapDeck.joint_local_separated_deck hn A B wa wb a _ deck
    intro x
    have idg (R : Fin n → Fin n → Prop) (z : Fin n) : GapDeck.inc R z = Nat.card {u : Fin n // R u z} := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      simp only [GapDeck.inc,GapDeck.bit,Finset.card_filter]
    have odg (z : Fin n) : GapDeck.out A z=Nat.card {u : Fin n // A z u}:=idg (Function.swap A) z
    have ci (F : Fintype (GapDeck.Rest a)) : @GapDeck.inc _ F (GapDeck.cardRel A a) x = Nat.card {u : Fin n // u ≠ a ∧ A u x} := by
      have E (G : Fintype (GapDeck.Rest a)) : @GapDeck.inc _ F (GapDeck.cardRel A a) x = @GapDeck.inc _ G (GapDeck.cardRel A a) x := by rw [Subsingleton.elim F G]
      exact (E _).trans (GapDeck.compact_card_inc A a x)
    have co (F : Fintype (GapDeck.Rest a)) : @GapDeck.out _ F (GapDeck.cardRel A a) x = Nat.card {u : Fin n // u ≠ a ∧ A x u} := by
      have E (G : Fintype (GapDeck.Rest a)) : @GapDeck.out _ F (GapDeck.cardRel A a) x = @GapDeck.out _ G (GapDeck.cardRel A a) x := by rw [Subsingleton.elim F G]
      exact (E _).trans (GapDeck.compact_card_out A a x)
    simpa only [GapDeck.jointSupport,idg,odg,ci,co] using hs x x.property
  · obtain ⟨b,a,h⟩:=h
    cases b
    · have d : OMA.S_mo_105613.HaveSameDeck (Function.swap A) (Function.swap B) := by
        obtain ⟨m,hm⟩:=deck
        refine ⟨m,fun x=>?_⟩
        obtain ⟨e,he⟩:=hm x
        exact ⟨e,fun x y=>he y x⟩
      have h' := GapDeck.compact_source_branch hn (Function.swap A) (Function.swap B)
        (GapDeck.compact_rev_wf A wa) (GapDeck.compact_rev_wf B wb) a (by simpa [Function.swap] using h) d
      obtain ⟨e,he⟩:=h'
      exact ⟨e,fun x y=>he y x⟩
    · exact GapDeck.compact_source_branch hn A B wa wb a (by simpa using h) deck
