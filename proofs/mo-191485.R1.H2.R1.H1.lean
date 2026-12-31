import OMAReductions.R_mo_191485_R1_H2_R1
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

namespace MO191485H1

open OMA.S_mo_191485

section TraceMonoid

variable {m : ℕ}

abbrev Letter (m : ℕ) := Fin m × Bool

def invL (a : Letter m) : Letter m := (a.1, !a.2)

@[simp] lemma invL_invL (a : Letter m) : invL (invL a) = a := by
  cases a with | mk i b => simp [invL]

@[simp] lemma invL_fst (a : Letter m) : (invL a).1 = a.1 := rfl

lemma invL_ne (a : Letter m) : invL a ≠ a := by
  cases a with
  | mk i b =>
    intro h
    have hb : (!b) = b := congrArg Prod.snd h
    cases b <;> simp at hb

lemma invL_injective : Function.Injective (invL (m := m)) := by
  intro a b h
  have := congrArg invL h
  simpa using this

def comm (Γ : SimpleGraph (Fin m)) (a b : Letter m) : Prop := Γ.Adj a.1 b.1

lemma comm_symm {Γ : SimpleGraph (Fin m)} {a b : Letter m} (h : comm Γ a b) : comm Γ b a :=
  Γ.adj_symm h

lemma not_comm_self (Γ : SimpleGraph (Fin m)) (a : Letter m) : ¬ comm Γ a a :=
  Γ.loopless.irrefl a.1

lemma comm_invL_left {Γ : SimpleGraph (Fin m)} {a b : Letter m} :
    comm Γ (invL a) b ↔ comm Γ a b := Iff.rfl

lemma comm_invL_right {Γ : SimpleGraph (Fin m)} {a b : Letter m} :
    comm Γ a (invL b) ↔ comm Γ a b := Iff.rfl

lemma ne_of_comm {Γ : SimpleGraph (Fin m)} {a b : Letter m} (h : comm Γ a b) : a ≠ b := by
  intro hab
  subst hab
  exact not_comm_self Γ a h

lemma ne_invL_of_comm {Γ : SimpleGraph (Fin m)} {a b : Letter m} (h : comm Γ a b) :
    a ≠ invL b := by
  intro hab
  rw [hab] at h
  exact not_comm_self Γ b (comm_invL_left.mp h)

def evalL (Γ : SimpleGraph (Fin m)) (a : Letter m) : Artin Γ :=
  if a.2 then PresentedGroup.of a.1 else (PresentedGroup.of a.1)⁻¹

lemma evalL_invL (Γ : SimpleGraph (Fin m)) (a : Letter m) :
    evalL Γ (invL a) = (evalL Γ a)⁻¹ := by
  cases a with | mk i b => cases b <;> simp [evalL, invL]

lemma evalL_comm (Γ : SimpleGraph (Fin m)) {a b : Letter m} (h : comm Γ a b) :
    evalL Γ a * evalL Γ b = evalL Γ b * evalL Γ a := by
  have hrel :
      FreeGroup.of a.1 * FreeGroup.of b.1 * (FreeGroup.of a.1)⁻¹ * (FreeGroup.of b.1)⁻¹ ∈
        relators Γ := ⟨a.1, b.1, h, rfl⟩
  have h1 :
      PresentedGroup.of (rels := relators Γ) a.1 * PresentedGroup.of b.1 *
        (PresentedGroup.of a.1)⁻¹ * (PresentedGroup.of b.1)⁻¹ = 1 := by
    have := PresentedGroup.one_of_mem hrel
    simpa [PresentedGroup.of, map_mul, map_inv] using this
  have hcomm : Commute (PresentedGroup.of (rels := relators Γ) a.1) (PresentedGroup.of b.1) := by
    rw [commute_iff_eq]
    have h2 :
        PresentedGroup.of (rels := relators Γ) a.1 * PresentedGroup.of b.1 *
          (PresentedGroup.of a.1)⁻¹ = PresentedGroup.of b.1 :=
      eq_of_mul_inv_eq_one h1
    exact eq_mul_of_mul_inv_eq h2
  cases a with
  | mk i ba =>
    cases b with
    | mk j bb =>
      cases ba <;> cases bb
      · exact hcomm.inv_left.inv_right.eq
      · exact hcomm.inv_left.eq
      · exact hcomm.inv_right.eq
      · exact hcomm.eq

def evalW (Γ : SimpleGraph (Fin m)) (w : List (Letter m)) : Artin Γ :=
  (w.map (evalL Γ)).prod

@[simp] lemma evalW_nil (Γ : SimpleGraph (Fin m)) : evalW Γ [] = 1 := rfl
@[simp] lemma evalW_cons (Γ : SimpleGraph (Fin m)) (a : Letter m) (w : List (Letter m)) :
    evalW Γ (a :: w) = evalL Γ a * evalW Γ w := rfl
@[simp] lemma evalW_append (Γ : SimpleGraph (Fin m)) (u v : List (Letter m)) :
    evalW Γ (u ++ v) = evalW Γ u * evalW Γ v := by
  simp [evalW, List.map_append, List.prod_append]

def invW (w : List (Letter m)) : List (Letter m) := (w.map invL).reverse

@[simp] lemma invW_nil : invW ([] : List (Letter m)) = [] := rfl
@[simp] lemma invW_singleton (a : Letter m) : invW [a] = [invL a] := rfl
@[simp] lemma invW_append (u v : List (Letter m)) : invW (u ++ v) = invW v ++ invW u := by
  simp [invW, List.map_append, List.reverse_append]
@[simp] lemma invW_cons (a : Letter m) (w : List (Letter m)) :
    invW (a :: w) = invW w ++ [invL a] := by
  simp [invW]
@[simp] lemma invW_invW (w : List (Letter m)) : invW (invW w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]
@[simp] lemma invW_length (w : List (Letter m)) : (invW w).length = w.length := by
  simp [invW]

lemma evalW_invW (Γ : SimpleGraph (Fin m)) (w : List (Letter m)) :
    evalW Γ (invW w) = (evalW Γ w)⁻¹ := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp [invW_cons, ih, evalL_invL, mul_inv_rev]

def proj (p q : Fin m) (w : List (Letter m)) : List (Letter m) :=
  w.filter (fun a => decide (a.1 = p ∨ a.1 = q))

@[simp] lemma proj_nil (p q : Fin m) : proj p q ([] : List (Letter m)) = [] := rfl
@[simp] lemma proj_append (p q : Fin m) (u v : List (Letter m)) :
    proj p q (u ++ v) = proj p q u ++ proj p q v := List.filter_append ..

lemma proj_invW (p q : Fin m) (w : List (Letter m)) :
    proj p q (invW w) = invW (proj p q w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [invW_cons, proj_append, ih]
    by_cases h : a.1 = p ∨ a.1 = q
    · have h1 : proj p q [invL a] = [invL a] := by simp [proj, h]
      have h2 : proj p q (a :: w) = a :: proj p q w := by simp [proj, h]
      rw [h1, h2, invW_cons]
    · have h1 : proj p q [invL a] = [] := by
        simp only [proj, List.filter_cons, List.filter_nil, invL_fst, h, decide_false,
          Bool.false_eq_true, ↓reduceIte]
      have h2 : proj p q (a :: w) = proj p q w := by
        simp only [proj, List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [h1, h2, List.append_nil]

lemma count_eq_count_proj (a : Letter m) (w : List (Letter m)) :
    w.count a = (proj a.1 a.1 w).count a := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases h : b.1 = a.1
    · have hp : proj a.1 a.1 (b :: w) = b :: proj a.1 a.1 w := by simp [proj, h]
      rw [hp, List.count_cons, List.count_cons, ih]
    · have hp : proj a.1 a.1 (b :: w) = proj a.1 a.1 w := by simp [proj, h]
      have hba : (b == a) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro heq
        exact h (congrArg Prod.fst heq)
      rw [hp, List.count_cons, hba]
      simpa using ih

def TraceEq (Γ : SimpleGraph (Fin m)) (u v : List (Letter m)) : Prop :=
  ∀ p q : Fin m, ¬ Γ.Adj p q → proj p q u = proj p q v

lemma traceEq_refl (Γ : SimpleGraph (Fin m)) (u : List (Letter m)) : TraceEq Γ u u :=
  fun _ _ _ => rfl

lemma traceEq_symm {Γ : SimpleGraph (Fin m)} {u v : List (Letter m)} (h : TraceEq Γ u v) :
    TraceEq Γ v u := fun p q hpq => (h p q hpq).symm

lemma traceEq_trans {Γ : SimpleGraph (Fin m)} {u v w : List (Letter m)}
    (h1 : TraceEq Γ u v) (h2 : TraceEq Γ v w) : TraceEq Γ u w :=
  fun p q hpq => (h1 p q hpq).trans (h2 p q hpq)

def TraceSetoid (Γ : SimpleGraph (Fin m)) : Setoid (List (Letter m)) where
  r := TraceEq Γ
  iseqv := ⟨traceEq_refl Γ, traceEq_symm, traceEq_trans⟩

lemma traceEq_append {Γ : SimpleGraph (Fin m)} {u₁ u₂ v₁ v₂ : List (Letter m)}
    (hu : TraceEq Γ u₁ u₂) (hv : TraceEq Γ v₁ v₂) : TraceEq Γ (u₁ ++ v₁) (u₂ ++ v₂) := by
  intro p q hpq
  simp [proj_append, hu p q hpq, hv p q hpq]

lemma traceEq_cancel_left {Γ : SimpleGraph (Fin m)} {u v₁ v₂ : List (Letter m)}
    (h : TraceEq Γ (u ++ v₁) (u ++ v₂)) : TraceEq Γ v₁ v₂ := by
  intro p q hpq
  have hp := h p q hpq
  simp only [proj_append] at hp
  exact List.append_cancel_left hp

lemma traceEq_cancel_right {Γ : SimpleGraph (Fin m)} {u₁ u₂ v : List (Letter m)}
    (h : TraceEq Γ (u₁ ++ v) (u₂ ++ v)) : TraceEq Γ u₁ u₂ := by
  intro p q hpq
  have hp := h p q hpq
  simp only [proj_append] at hp
  exact List.append_cancel_right hp

lemma traceEq_invW {Γ : SimpleGraph (Fin m)} {u v : List (Letter m)}
    (h : TraceEq Γ u v) : TraceEq Γ (invW u) (invW v) := by
  intro p q hpq
  rw [proj_invW, proj_invW, h p q hpq]

lemma traceEq_count {Γ : SimpleGraph (Fin m)} {u v : List (Letter m)}
    (h : TraceEq Γ u v) (a : Letter m) : u.count a = v.count a := by
  rw [count_eq_count_proj a u, count_eq_count_proj a v, h a.1 a.1 (Γ.loopless.irrefl a.1)]

lemma traceEq_perm {Γ : SimpleGraph (Fin m)} {u v : List (Letter m)}
    (h : TraceEq Γ u v) : u.Perm v :=
  List.perm_iff_count.mpr (traceEq_count h)

lemma traceEq_length {Γ : SimpleGraph (Fin m)} {u v : List (Letter m)}
    (h : TraceEq Γ u v) : u.length = v.length :=
  (traceEq_perm h).length_eq

lemma traceEq_mem {Γ : SimpleGraph (Fin m)} {u v : List (Letter m)}
    (h : TraceEq Γ u v) {a : Letter m} : a ∈ u ↔ a ∈ v :=
  (traceEq_perm h).mem_iff

lemma traceEq_swap {Γ : SimpleGraph (Fin m)} {a b : Letter m} (h : comm Γ a b) :
    TraceEq Γ [a, b] [b, a] := by
  intro p q hpq
  simp only [proj, List.filter_cons, List.filter_nil]
  by_cases ha : a.1 = p ∨ a.1 = q <;> by_cases hb : b.1 = p ∨ b.1 = q
  · exfalso
    have hne : a.1 ≠ b.1 := Γ.ne_of_adj h
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hne (ha.trans hb.symm)
    · exact hpq (ha ▸ hb ▸ h)
    · exact hpq (Γ.adj_symm (ha ▸ hb ▸ h))
    · exact hne (ha.trans hb.symm)
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

lemma traceEq_move_front {Γ : SimpleGraph (Fin m)} {a : Letter m} {p q : List (Letter m)}
    (h : ∀ c ∈ p, comm Γ a c) : TraceEq Γ (p ++ a :: q) (a :: (p ++ q)) := by
  induction p with
  | nil => exact traceEq_refl Γ _
  | cons c p ih =>
    have hc : comm Γ a c := h c (by simp)
    have hp : ∀ d ∈ p, comm Γ a d := fun d hd => h d (by simp [hd])
    have step1 : TraceEq Γ (c :: (p ++ a :: q)) (c :: a :: (p ++ q)) := by
      simpa using traceEq_append (traceEq_refl Γ [c]) (ih hp)
    have step2 : TraceEq Γ (c :: a :: (p ++ q)) (a :: c :: (p ++ q)) := by
      simpa using traceEq_append (traceEq_swap (comm_symm hc)) (traceEq_refl Γ (p ++ q))
    exact traceEq_trans step1 step2

lemma split_first_fst {w : List (Letter m)} {i : Fin m} (h : ∃ b ∈ w, b.1 = i) :
    ∃ p b q, w = p ++ b :: q ∧ b.1 = i ∧ ∀ c ∈ p, c.1 ≠ i := by
  induction w with
  | nil => rcases h with ⟨b, hb, _⟩; simp at hb
  | cons d w ih =>
    by_cases hd : d.1 = i
    · exact ⟨[], d, w, rfl, hd, by simp⟩
    · have hw : ∃ b ∈ w, b.1 = i := by
        rcases h with ⟨b, hb, hbi⟩
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact absurd hbi hd
        · exact ⟨b, hb, hbi⟩
      rcases ih hw with ⟨p, b, q, rfl, hbi, hp⟩
      refine ⟨d :: p, b, q, rfl, hbi, ?_⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hd
      · exact hp c hc

lemma proj_eq_nil_of_forall {p q : Fin m} {w : List (Letter m)}
    (h : ∀ c ∈ w, c.1 ≠ p ∧ c.1 ≠ q) : proj p q w = [] := by
  rw [proj, List.filter_eq_nil_iff]
  intro c hc
  simp [h c hc]

lemma traceEq_cons_extract {Γ : SimpleGraph (Fin m)} {a : Letter m} {w u : List (Letter m)}
    (h : TraceEq Γ w (a :: u)) :
    ∃ p q, w = p ++ a :: q ∧ (∀ c ∈ p, comm Γ a c) ∧ TraceEq Γ (p ++ q) u := by
  have ha_mem : a ∈ w := (traceEq_mem h).mpr (by simp)
  rcases split_first_fst ⟨a, ha_mem, rfl⟩ with ⟨p, b, q, rfl, hba, hp⟩
  have hproj_aa : proj a.1 a.1 (p ++ b :: q) = proj a.1 a.1 (a :: u) :=
    h a.1 a.1 (Γ.loopless.irrefl a.1)
  have hp_nil : proj a.1 a.1 p = [] := proj_eq_nil_of_forall (fun c hc => ⟨hp c hc, hp c hc⟩)
  have hb_eq : b = a := by
    rw [proj_append, hp_nil, List.nil_append] at hproj_aa
    simp [proj, hba] at hproj_aa
    exact hproj_aa.1
  rcases hb_eq with rfl
  have hcomm : ∀ c ∈ p, comm Γ b c := by
    intro c hc
    by_contra hnc
    have hproj_ac : proj b.1 c.1 (p ++ b :: q) = proj b.1 c.1 (b :: u) := h b.1 c.1 hnc
    have hc_in : c ∈ proj b.1 c.1 p := by
      simp [proj, hc]
    cases hpp : proj b.1 c.1 p with
    | nil => rw [hpp] at hc_in; simp at hc_in
    | cons d ds =>
      have hd_mem : d ∈ p := (List.mem_filter.mp (hpp ▸ List.mem_cons_self)).1
      rw [proj_append, hpp] at hproj_ac
      have hproj_rhs : proj b.1 c.1 (b :: u) = b :: proj b.1 c.1 u := by simp [proj]
      rw [hproj_rhs, List.cons_append] at hproj_ac
      exact hp d hd_mem (congrArg Prod.fst (List.cons.inj hproj_ac).1)
  have hmove : TraceEq Γ (b :: (p ++ q)) (b :: u) :=
    traceEq_trans (traceEq_symm (traceEq_move_front hcomm)) h
  have hrem : TraceEq Γ (p ++ q) u :=
    traceEq_cancel_left (u := [b]) (by simpa using hmove)
  exact ⟨p, q, rfl, hcomm, hrem⟩

lemma evalW_comm_left (Γ : SimpleGraph (Fin m)) {a : Letter m} {p : List (Letter m)}
    (h : ∀ c ∈ p, comm Γ a c) :
    evalL Γ a * evalW Γ p = evalW Γ p * evalL Γ a := by
  induction p with
  | nil => simp
  | cons c p ih =>
    have hc : comm Γ a c := h c (by simp)
    have hp : ∀ d ∈ p, comm Γ a d := fun d hd => h d (by simp [hd])
    calc
      evalL Γ a * (evalL Γ c * evalW Γ p)
          = (evalL Γ a * evalL Γ c) * evalW Γ p := (mul_assoc _ _ _).symm
      _ = (evalL Γ c * evalL Γ a) * evalW Γ p := by rw [evalL_comm Γ hc]
      _ = evalL Γ c * (evalL Γ a * evalW Γ p) := mul_assoc _ _ _
      _ = evalL Γ c * (evalW Γ p * evalL Γ a) := by rw [ih hp]
      _ = (evalL Γ c * evalW Γ p) * evalL Γ a := (mul_assoc _ _ _).symm

lemma traceEq_evalW {Γ : SimpleGraph (Fin m)} {u v : List (Letter m)}
    (h : TraceEq Γ u v) : evalW Γ u = evalW Γ v := by
  suffices ∀ n (u v : List (Letter m)), u.length = n → TraceEq Γ u v → evalW Γ u = evalW Γ v by
    exact this u.length u v rfl h
  intro n
  induction n with
  | zero =>
    intro u v hu htr
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero ((traceEq_length htr).symm.trans hu)
    subst hu0; subst hv0; rfl
  | succ n ih =>
    intro u v hu htr
    cases u with
    | nil => simp at hu
    | cons a u' =>
      rcases traceEq_cons_extract (traceEq_symm htr) with ⟨p, q, rfl, hcomm, hrem⟩
      have hu' : u'.length = n := by simpa using hu
      have hih : evalW Γ u' = evalW Γ (p ++ q) := ih u' (p ++ q) hu' (traceEq_symm hrem)
      calc
        evalW Γ (a :: u') = evalL Γ a * evalW Γ (p ++ q) := by rw [evalW_cons, hih]
        _ = (evalL Γ a * evalW Γ p) * evalW Γ q := by rw [evalW_append, mul_assoc]
        _ = (evalW Γ p * evalL Γ a) * evalW Γ q := by rw [evalW_comm_left Γ hcomm]
        _ = evalW Γ (p ++ a :: q) := by simp [mul_assoc]

abbrev Trace (Γ : SimpleGraph (Fin m)) := Quotient (TraceSetoid Γ)

namespace Trace

variable {Γ : SimpleGraph (Fin m)}

abbrev mk (w : List (Letter m)) : Trace Γ := Quotient.mk (TraceSetoid Γ) w

lemma mk_eq_mk {u v : List (Letter m)} : mk (Γ := Γ) u = mk v ↔ TraceEq Γ u v :=
  Quotient.eq

instance : Monoid (Trace Γ) where
  one := mk []
  mul := Quotient.lift₂ (fun u v => mk (u ++ v)) (fun _ _ _ _ hu hv =>
    Quotient.sound (traceEq_append hu hv))
  mul_assoc := fun x y z => by
    refine Quotient.inductionOn₃ x y z ?_
    intro u v w
    exact Quotient.sound (by rw [List.append_assoc])
  one_mul := fun x => by
    refine Quotient.inductionOn x ?_
    intro u
    exact Quotient.sound (by rw [List.nil_append])
  mul_one := fun x => by
    refine Quotient.inductionOn x ?_
    intro u
    exact Quotient.sound (by rw [List.append_nil])

@[simp] lemma mk_nil : mk (Γ := Γ) [] = 1 := rfl
@[simp] lemma mk_append (u v : List (Letter m)) : mk (Γ := Γ) (u ++ v) = mk u * mk v := rfl

def single (a : Letter m) : Trace Γ := mk [a]

lemma mk_cons (a : Letter m) (u : List (Letter m)) :
    mk (Γ := Γ) (a :: u) = single a * mk u := rfl

lemma single_comm {a b : Letter m} (h : comm Γ a b) :
    single (Γ := Γ) a * single b = single b * single a :=
  Quotient.sound (traceEq_swap h)

lemma mul_left_cancel {x y z : Trace Γ} (h : x * y = x * z) : y = z := by
  refine Quotient.inductionOn₃ x y z (fun u v w h => ?_) h
  exact Quotient.sound (traceEq_cancel_left (Quotient.exact h))

lemma mul_right_cancel {x y z : Trace Γ} (h : x * z = y * z) : x = y := by
  refine Quotient.inductionOn₃ x y z (fun u v w h => ?_) h
  exact Quotient.sound (traceEq_cancel_right (Quotient.exact h))

def length : Trace Γ → ℕ :=
  Quotient.lift List.length (fun _ _ h => traceEq_length h)

@[simp] lemma length_mk (u : List (Letter m)) : length (mk (Γ := Γ) u) = u.length := rfl
@[simp] lemma length_one : length (1 : Trace Γ) = 0 := rfl
@[simp] lemma length_single (a : Letter m) : length (single (Γ := Γ) a) = 1 := rfl
@[simp] lemma length_mul (x y : Trace Γ) : length (x * y) = length x + length y := by
  refine Quotient.inductionOn₂ x y (fun u v => ?_)
  exact List.length_append

@[simp] lemma length_pow (x : Trace Γ) (n : ℕ) : length (x ^ n) = n * length x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, length_mul, ih, Nat.succ_mul]

lemma eq_one_of_length_eq_zero {x : Trace Γ} (h : length x = 0) : x = 1 := by
  refine Quotient.inductionOn x (fun u h => ?_) h
  have hu : u = [] := List.eq_nil_of_length_eq_zero h
  subst hu; rfl

lemma eq_one_iff_length_eq_zero {x : Trace Γ} : x = 1 ↔ length x = 0 :=
  ⟨fun h => h ▸ rfl, eq_one_of_length_eq_zero⟩

lemma single_injective : Function.Injective (single (Γ := Γ)) := by
  intro a b h
  have htr : TraceEq Γ [a] [b] := Quotient.exact h
  have ha : a ∈ ([b] : List (Letter m)) := (traceEq_mem htr).mp (by simp)
  simpa using ha

lemma single_eq_single {a b : Letter m} : single (Γ := Γ) a = single b ↔ a = b :=
  single_injective.eq_iff

def inv : Trace Γ → Trace Γ :=
  Quotient.lift (fun u => mk (invW u)) (fun _ _ h => Quotient.sound (traceEq_invW h))

@[simp] lemma inv_mk (u : List (Letter m)) : inv (mk (Γ := Γ) u) = mk (invW u) := rfl
@[simp] lemma inv_one : inv (1 : Trace Γ) = 1 := rfl
@[simp] lemma inv_single (a : Letter m) : inv (single (Γ := Γ) a) = single (invL a) := rfl
@[simp] lemma inv_mul (x y : Trace Γ) : inv (x * y) = inv y * inv x := by
  refine Quotient.inductionOn₂ x y (fun u v => ?_)
  exact Quotient.sound (by rw [invW_append])
@[simp] lemma inv_inv (x : Trace Γ) : inv (inv x) = x := by
  refine Quotient.inductionOn x (fun u => ?_)
  exact Quotient.sound (by rw [invW_invW])
@[simp] lemma inv_pow (x : Trace Γ) (n : ℕ) : inv (x ^ n) = (inv x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ', inv_mul, ih]
@[simp] lemma length_inv (x : Trace Γ) : length (inv x) = length x := by
  refine Quotient.inductionOn x (fun u => ?_)
  exact invW_length u

lemma inv_injective : Function.Injective (inv (Γ := Γ)) := by
  intro x y h
  have := congrArg inv h
  simpa using this

def count (a : Letter m) : Trace Γ → ℕ :=
  Quotient.lift (fun u => u.count a) (fun _ _ h => traceEq_count h a)

@[simp] lemma count_mk (a : Letter m) (u : List (Letter m)) :
    count a (mk (Γ := Γ) u) = u.count a := rfl
@[simp] lemma count_one (a : Letter m) : count a (1 : Trace Γ) = 0 := rfl
@[simp] lemma count_mul (a : Letter m) (x y : Trace Γ) :
    count a (x * y) = count a x + count a y := by
  refine Quotient.inductionOn₂ x y (fun u v => ?_)
  exact List.count_append
@[simp] lemma count_pow (a : Letter m) (x : Trace Γ) (n : ℕ) :
    count a (x ^ n) = n * count a x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, count_mul, ih, Nat.succ_mul]
lemma count_le_length (a : Letter m) (x : Trace Γ) : count a x ≤ length x := by
  refine Quotient.inductionOn x (fun u => ?_)
  exact List.count_le_length

def mem (a : Letter m) : Trace Γ → Prop :=
  Quotient.lift (fun u => a ∈ u) (fun _ _ h => propext (traceEq_mem h))

@[simp] lemma mem_mk (a : Letter m) (u : List (Letter m)) : mem a (mk (Γ := Γ) u) ↔ a ∈ u := Iff.rfl
@[simp] lemma not_mem_one (a : Letter m) : ¬ mem a (1 : Trace Γ) := by
  change a ∉ ([] : List (Letter m)); simp
@[simp] lemma mem_single (a b : Letter m) : mem a (single (Γ := Γ) b) ↔ a = b := by
  change a ∈ ([b] : List (Letter m)) ↔ a = b; simp
@[simp] lemma mem_mul (a : Letter m) (x y : Trace Γ) : mem a (x * y) ↔ mem a x ∨ mem a y := by
  refine Quotient.inductionOn₂ x y (fun u v => ?_)
  exact List.mem_append
lemma mem_inv (a : Letter m) (x : Trace Γ) : mem a (inv x) ↔ mem (invL a) x := by
  refine Quotient.inductionOn x (fun u => ?_)
  change a ∈ (u.map invL).reverse ↔ invL a ∈ u
  simp only [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨b, hb, hba⟩
    rw [← hba, invL_invL]
    exact hb
  · intro h
    exact ⟨invL a, h, invL_invL a⟩
lemma mem_iff_count_pos (a : Letter m) (x : Trace Γ) : mem a x ↔ 0 < count a x := by
  refine Quotient.inductionOn x (fun u => ?_)
  exact List.count_pos_iff.symm
lemma mem_of_mem_pow {a : Letter m} {x : Trace Γ} {n : ℕ} (h : mem a (x ^ n)) : mem a x := by
  induction n with
  | zero => exact absurd h (not_mem_one a)
  | succ n ih =>
    rw [pow_succ, mem_mul] at h
    exact h.elim ih id

def CommTrace (a : Letter m) (x : Trace Γ) : Prop := ∀ b, mem b x → comm Γ a b

def CommTraces (x y : Trace Γ) : Prop := ∀ a b, mem a x → mem b y → comm Γ a b

lemma commTrace_mul_iff {a : Letter m} {x y : Trace Γ} :
    CommTrace a (x * y) ↔ CommTrace a x ∧ CommTrace a y := by
  simp [CommTrace, mem_mul, or_imp, forall_and]

lemma commTrace_inv_iff {a : Letter m} {x : Trace Γ} :
    CommTrace a (inv x) ↔ CommTrace a x := by
  constructor
  · intro h b hb
    exact comm_invL_right.mp (h (invL b) ((mem_inv (invL b) x).mpr (by simpa using hb)))
  · intro h b hb
    exact comm_invL_right.mp (h (invL b) ((mem_inv b x).mp hb))

lemma commTrace_invL_iff {a : Letter m} {x : Trace Γ} :
    CommTrace (invL a) x ↔ CommTrace a x := by
  simp [CommTrace, comm_invL_left]

lemma single_mul_eq_mul_single {a : Letter m} {x : Trace Γ} (h : CommTrace a x) :
    single a * x = x * single a := by
  refine Quotient.inductionOn x (fun u h => ?_) h
  have hu : ∀ c ∈ u, comm Γ a c := fun c hc => h c hc
  exact Quotient.sound (traceEq_symm (by simpa using traceEq_move_front (q := []) hu))

lemma mul_comm_of_commTraces {x y : Trace Γ} (h : CommTraces x y) : x * y = y * x := by
  refine Quotient.inductionOn x (fun u h => ?_) h
  induction u with
  | nil =>
    change 1 * y = y * 1
    simp
  | cons a u ih =>
    have ha : CommTrace a y := fun b hb => h a b (by change a ∈ a :: u; simp) hb
    have hu : CommTraces (mk u) y := fun c b hc hb =>
      h c b (by change c ∈ a :: u; exact List.mem_cons_of_mem a hc) hb
    calc
      mk (a :: u) * y = single a * (mk u * y) := by rw [mk_cons, mul_assoc]
      _ = single a * (y * mk u) := by rw [ih hu]
      _ = (single a * y) * mk u := (mul_assoc _ _ _).symm
      _ = (y * single a) * mk u := by rw [single_mul_eq_mul_single ha]
      _ = y * mk (a :: u) := by rw [mul_assoc, ← mk_cons]

def eval : Trace Γ →* Artin Γ where
  toFun := Quotient.lift (evalW Γ) (fun _ _ h => traceEq_evalW h)
  map_one' := rfl
  map_mul' := fun x y => by
    refine Quotient.inductionOn₂ x y (fun u v => ?_)
    exact evalW_append Γ u v

@[simp] lemma eval_mk (u : List (Letter m)) : eval (mk (Γ := Γ) u) = evalW Γ u := rfl
@[simp] lemma eval_single (a : Letter m) : eval (single (Γ := Γ) a) = evalL Γ a := by
  change evalW Γ [a] = evalL Γ a
  simp [evalW]
@[simp] lemma eval_inv (x : Trace Γ) : eval (inv x) = (eval x)⁻¹ := by
  refine Quotient.inductionOn x (fun u => ?_)
  exact evalW_invW Γ u

lemma exists_cons_of_ne_one {x : Trace Γ} (hx : x ≠ 1) : ∃ a x', x = single a * x' := by
  refine Quotient.inductionOn x (fun u hx => ?_) hx
  cases u with
  | nil => exact absurd rfl hx
  | cons a u' => exact ⟨a, mk u', rfl⟩

lemma exists_snoc_of_ne_one {x : Trace Γ} (hx : x ≠ 1) : ∃ x' a, x = x' * single a := by
  have hinv : inv x ≠ 1 := fun h => hx (by rw [← inv_inv x, h, inv_one])
  rcases exists_cons_of_ne_one hinv with ⟨a, y, hy⟩
  refine ⟨inv y, invL a, ?_⟩
  have := congrArg inv hy
  simpa using this

/-- One-step Levi decomposition for `u * v = single a * w`. -/
lemma mul_eq_single_mul {u v w : Trace Γ} {a : Letter m} (h : u * v = single a * w) :
    (∃ u', u = single a * u' ∧ w = u' * v) ∨
      (CommTrace a u ∧ ∃ v', v = single a * v' ∧ w = u * v') := by
  refine Quotient.inductionOn₃ u v w (fun lu lv lw h => ?_) h
  have htr : TraceEq Γ (lu ++ lv) (a :: lw) := Quotient.exact h
  rcases traceEq_cons_extract htr with ⟨p, q, hpq, hcomm, hrem⟩
  rcases List.append_eq_append_iff.mp hpq with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
  · -- p = lu ++ r, lv = r ++ a :: q
    right
    refine ⟨fun c hc => hcomm c (by rw [hr1]; exact List.mem_append_left r hc), mk (r ++ q), ?_, ?_⟩
    · rw [hr2]
      have hcomm_r : ∀ c ∈ r, comm Γ a c := fun c hc => hcomm c (by rw [hr1]; exact List.mem_append_right lu hc)
      exact Quotient.sound (traceEq_move_front hcomm_r)
    · rw [hr1, List.append_assoc] at hrem
      exact Quotient.sound (traceEq_symm hrem)
  · -- lu = p ++ r, a :: q = r ++ lv
    cases r with
    | nil =>
      -- lu = p, a :: q = lv
      right
      refine ⟨fun c hc => hcomm c (by change c ∈ lu at hc; simpa [hr1] using hc), mk q, ?_, ?_⟩
      · exact Quotient.sound (by rw [List.nil_append] at hr2; rw [← hr2]; exact traceEq_refl Γ _)
      · rw [List.append_nil] at hr1
        subst hr1
        exact Quotient.sound (traceEq_symm hrem)
    | cons b r' =>
      -- lu = p ++ b :: r', a :: q = b :: (r' ++ lv)
      rw [List.cons_append] at hr2
      rcases List.cons.inj hr2 with ⟨rfl, rfl⟩
      left
      refine ⟨mk (p ++ r'), ?_, ?_⟩
      · rw [hr1]
        exact Quotient.sound (traceEq_move_front hcomm)
      · exact Quotient.sound (by rw [List.append_assoc]; exact traceEq_symm hrem)

/-- Left-prefix pair lemma (immediate corollary of `mul_eq_single_mul`). -/
lemma single_mul_eq_single_mul {a b : Letter m} {x y : Trace Γ}
    (h : single a * x = single b * y) (hne : a ≠ b) :
    comm Γ a b ∧ ∃ z, x = single b * z ∧ y = single a * z := by
  rcases mul_eq_single_mul h with ⟨u', hu', _⟩ | ⟨hcomm, x', hx', hy'⟩
  · exfalso
    have hlen : (1 : ℕ) = 1 + length u' := by
      simpa using congrArg length hu'
    have hu0 : u' = 1 := eq_one_of_length_eq_zero (by omega)
    rw [hu0, mul_one, single_eq_single] at hu'
    exact hne hu'
  · have hab : comm Γ b a := hcomm a (by simp)
    exact ⟨comm_symm hab, x', hx', hy'⟩

/-- Full Levi's Lemma on traces. -/
theorem levi {u v x y : Trace Γ} (h : u * v = x * y) :
    ∃ a b c d : Trace Γ,
      u = a * b ∧ v = c * d ∧ x = a * c ∧ y = b * d ∧ CommTraces b c := by
  suffices ∀ n (u v x y : Trace Γ), length x = n → u * v = x * y →
      ∃ a b c d : Trace Γ,
        u = a * b ∧ v = c * d ∧ x = a * c ∧ y = b * d ∧ CommTraces b c by
    exact this (length x) u v x y rfl h
  intro n
  induction n with
  | zero =>
    intro u v x y hx huv
    have hx1 : x = 1 := eq_one_of_length_eq_zero hx
    subst hx1
    rw [one_mul] at huv
    refine ⟨1, u, 1, v, by simp, by simp, by simp, by simpa using huv.symm, ?_⟩
    intro p q _ hq
    exact absurd hq (not_mem_one q)
  | succ n ih =>
    intro u v x y hx huv
    have hxne : x ≠ 1 := fun h1 => by simp [h1] at hx
    rcases exists_cons_of_ne_one hxne with ⟨t, x', rfl⟩
    have hx'len : length x' = n := by
      simp only [length_mul, length_single] at hx
      omega
    rw [mul_assoc] at huv
    rcases mul_eq_single_mul huv with ⟨u', rfl, hrem⟩ | ⟨hcomm, v', rfl, hrem⟩
    · rcases ih u' v x' y hx'len hrem.symm with ⟨a', b, c, d, rfl, rfl, rfl, rfl, hbc⟩
      exact ⟨single t * a', b, c, d, by rw [mul_assoc], rfl, by rw [mul_assoc], rfl, hbc⟩
    · rcases ih u v' x' y hx'len hrem.symm with ⟨a, b, c', d, rfl, rfl, rfl, rfl, hbc'⟩
      have hta : CommTrace t a := (commTrace_mul_iff.mp hcomm).1
      have htb : CommTrace t b := (commTrace_mul_iff.mp hcomm).2
      refine ⟨a, b, single t * c', d, rfl, by rw [mul_assoc], ?_, rfl, ?_⟩
      · calc
          single t * (a * c') = (single t * a) * c' := (mul_assoc _ _ _).symm
          _ = (a * single t) * c' := by rw [single_mul_eq_mul_single hta]
          _ = a * (single t * c') := mul_assoc _ _ _
      · intro p q hp hq
        rw [mem_mul, mem_single] at hq
        rcases hq with rfl | hq
        · exact comm_symm (htb p hp)
        · exact hbc' p q hp hq

def Reduced (t : Trace Γ) : Prop :=
  ∀ x y : Trace Γ, ∀ a : Letter m, t ≠ x * single a * single (invL a) * y

lemma reduced_one : Reduced (1 : Trace Γ) := by
  intro x y a h
  have := congrArg length h
  simp at this
  omega

lemma reduced_single (a : Letter m) : Reduced (single (Γ := Γ) a) := by
  intro x y b h
  have := congrArg length h
  simp at this
  omega

lemma reduced_left {u v : Trace Γ} (h : Reduced (u * v)) : Reduced u := by
  intro x y a hu
  exact h x (y * v) a (by rw [hu]; simp [mul_assoc])

lemma reduced_right {u v : Trace Γ} (h : Reduced (u * v)) : Reduced v := by
  intro x y a hv
  exact h (u * x) y a (by rw [hv]; simp [mul_assoc])

lemma reduced_inv {t : Trace Γ} (h : Reduced t) : Reduced (inv t) := by
  intro x y a ht
  have := congrArg inv ht
  simp only [inv_inv, inv_mul, inv_single, invL_invL, mul_assoc] at this
  exact h (inv y) (inv x) a (by simpa [mul_assoc] using this)

lemma reduced_mul_single_left {t : Trace Γ} {a : Letter m}
    (ht : Reduced t) (hn : ¬ ∃ t', t = single (invL a) * t') :
    Reduced (single a * t) := by
  intro x y b h
  have h1 : x * (single b * single (invL b) * y) = single a * t := by
    simpa [mul_assoc] using h.symm
  rcases mul_eq_single_mul h1 with ⟨x', rfl, hrem⟩ | ⟨hcomm, w, hw, rfl⟩
  · exact ht x' y b (by simpa [mul_assoc] using hrem)
  · have hw1 : (single b * single (invL b)) * y = single a * w := by
      simpa [mul_assoc] using hw
    rcases mul_eq_single_mul hw1 with ⟨z, hz, rfl⟩ | ⟨_, y', rfl, rfl⟩
    · rcases mul_eq_single_mul hz with ⟨u, hu, hz'⟩ | ⟨hcomm_b, v, hv, _⟩
      · have hu0 : u = 1 := eq_one_of_length_eq_zero (by
          have := congrArg length hu; simp at this; omega)
        rw [hu0, mul_one, single_eq_single] at hu
        rcases hu with rfl
        rw [hu0, one_mul] at hz'
        subst hz'
        have hxa : single (invL b) * x = x * single (invL b) :=
          single_mul_eq_mul_single (commTrace_invL_iff.mpr hcomm)
        exact hn ⟨x * y, by rw [← mul_assoc, ← hxa, mul_assoc]⟩
      · have hv0 : v = 1 := eq_one_of_length_eq_zero (by
          have := congrArg length hv; simp at this; omega)
        rw [hv0, mul_one, single_eq_single] at hv
        have hab : comm Γ a b := hcomm_b b (by simp)
        rw [← hv] at hab
        exact not_comm_self Γ b (comm_invL_left.mp hab)
    · exact ht x y' b (by simp [mul_assoc])

abbrev RTrace (Γ : SimpleGraph (Fin m)) := { t : Trace Γ // Reduced t }

noncomputable def act (a : Letter m) (t : RTrace Γ) : RTrace Γ :=
  letI := Classical.propDecidable
  if h : ∃ t', t.1 = single (invL a) * t' then
    ⟨h.choose, reduced_right (h.choose_spec ▸ t.2)⟩
  else
    ⟨single a * t.1, reduced_mul_single_left t.2 h⟩

lemma act_of_prefix {a : Letter m} {t : RTrace Γ} {t' : Trace Γ}
    (h : t.1 = single (invL a) * t') : (act a t).1 = t' := by
  unfold act
  have hex : ∃ u, t.1 = single (invL a) * u := ⟨t', h⟩
  simp only [dif_pos hex]
  exact mul_left_cancel (hex.choose_spec.symm.trans h)

lemma act_of_not_prefix {a : Letter m} {t : RTrace Γ}
    (h : ¬ ∃ t', t.1 = single (invL a) * t') : (act a t).1 = single a * t.1 := by
  unfold act
  simp only [dif_neg h]

lemma act_invL_act (a : Letter m) (t : RTrace Γ) : act (invL a) (act a t) = t := by
  apply Subtype.ext
  by_cases h : ∃ t', t.1 = single (invL a) * t'
  · rcases h with ⟨t', ht'⟩
    have hact : (act a t).1 = t' := act_of_prefix ht'
    have hnot : ¬ ∃ u, (act a t).1 = single (invL (invL a)) * u := by
      rintro ⟨u, hu⟩
      rw [hact, invL_invL] at hu
      rw [hu] at ht'
      exact t.2 1 u (invL a) (by simpa [mul_assoc] using ht')
    rw [act_of_not_prefix hnot, hact, ← ht']
  · have hact : (act a t).1 = single a * t.1 := act_of_not_prefix h
    exact act_of_prefix (by simpa [invL_invL] using hact)

lemma act_comm {a b : Letter m} (hcomm : comm Γ a b) (t : RTrace Γ) :
    act a (act b t) = act b (act a t) := by
  apply Subtype.ext
  have hab : a ≠ b := ne_of_comm hcomm
  have haib : a ≠ invL b := ne_invL_of_comm hcomm
  have hbia : b ≠ invL a := ne_invL_of_comm (comm_symm hcomm)
  have hiaib : invL a ≠ invL b := fun h => hab (invL_injective h)
  by_cases ha : ∃ u, t.1 = single (invL a) * u <;> by_cases hb : ∃ v, t.1 = single (invL b) * v
  · rcases ha with ⟨u, hu⟩
    rcases hb with ⟨v, hv⟩
    rcases (single_mul_eq_single_mul (hu.symm.trans hv) hiaib).2 with ⟨z, huz, hvz⟩
    have h1 : (act b t).1 = v := act_of_prefix hv
    have h2 : (act a t).1 = u := act_of_prefix hu
    rw [act_of_prefix (h1.trans hvz), act_of_prefix (h2.trans huz)]
  · rcases ha with ⟨u, hu⟩
    have hbt : (act b t).1 = single b * t.1 := act_of_not_prefix hb
    have hcomm_bia : comm Γ b (invL a) := comm_invL_right.mpr (comm_symm hcomm)
    have hbt' : (act b t).1 = single (invL a) * (single b * u) := by
      rw [hbt, hu, ← mul_assoc, single_comm hcomm_bia, mul_assoc]
    have hat : (act a t).1 = u := act_of_prefix hu
    have hnot : ¬ ∃ z, (act a t).1 = single (invL b) * z := by
      rintro ⟨z, hz⟩
      rw [hat] at hz
      have hcomm_iaib : comm Γ (invL a) (invL b) := comm_invL_left.mpr (comm_invL_right.mpr hcomm)
      exact hb ⟨single (invL a) * z, by
        rw [hu, hz, ← mul_assoc, single_comm hcomm_iaib, mul_assoc]⟩
    rw [act_of_prefix hbt', act_of_not_prefix hnot, hat]
  · rcases hb with ⟨v, hv⟩
    have hat : (act a t).1 = single a * t.1 := act_of_not_prefix ha
    have hcomm_aib : comm Γ a (invL b) := comm_invL_right.mpr hcomm
    have hat' : (act a t).1 = single (invL b) * (single a * v) := by
      rw [hat, hv, ← mul_assoc, single_comm hcomm_aib, mul_assoc]
    have hbt : (act b t).1 = v := act_of_prefix hv
    have hnot : ¬ ∃ z, (act b t).1 = single (invL a) * z := by
      rintro ⟨z, hz⟩
      rw [hbt] at hz
      have hcomm_ibia : comm Γ (invL b) (invL a) :=
        comm_invL_left.mpr (comm_invL_right.mpr (comm_symm hcomm))
      exact ha ⟨single (invL b) * z, by
        rw [hv, hz, ← mul_assoc, single_comm hcomm_ibia, mul_assoc]⟩
    rw [act_of_not_prefix hnot, hbt, act_of_prefix hat']
  · have hbt : (act b t).1 = single b * t.1 := act_of_not_prefix hb
    have hat : (act a t).1 = single a * t.1 := act_of_not_prefix ha
    have hnot_a : ¬ ∃ z, (act b t).1 = single (invL a) * z := by
      rintro ⟨z, hz⟩
      rw [hbt] at hz
      rcases (single_mul_eq_single_mul hz hbia).2 with ⟨w, hw, _⟩
      exact ha ⟨w, hw⟩
    have hnot_b : ¬ ∃ z, (act a t).1 = single (invL b) * z := by
      rintro ⟨z, hz⟩
      rw [hat] at hz
      rcases (single_mul_eq_single_mul hz haib).2 with ⟨w, hw, _⟩
      exact hb ⟨w, hw⟩
    rw [act_of_not_prefix hnot_a, act_of_not_prefix hnot_b, hbt, hat,
      ← mul_assoc, ← mul_assoc, single_comm hcomm]

lemma eval_act (a : Letter m) (t : RTrace Γ) :
    eval (act a t).1 = evalL Γ a * eval t.1 := by
  by_cases h : ∃ t', t.1 = single (invL a) * t'
  · rcases h with ⟨t', ht'⟩
    rw [act_of_prefix ht', ht', map_mul, eval_single, evalL_invL, mul_inv_cancel_left]
  · rw [act_of_not_prefix h, map_mul, eval_single]

noncomputable def actPerm (i : Fin m) : Equiv.Perm (RTrace Γ) where
  toFun := act (i, true)
  invFun := act (i, false)
  left_inv := act_invL_act (i, true)
  right_inv := act_invL_act (i, false)

lemma actPerm_comm {i j : Fin m} (h : Γ.Adj i j) :
    actPerm (Γ := Γ) i * actPerm j = actPerm j * actPerm i :=
  Equiv.ext fun t => act_comm (a := (i, true)) (b := (j, true)) h t

noncomputable def rho : Artin Γ →* Equiv.Perm (RTrace Γ) :=
  PresentedGroup.toGroup (f := actPerm (Γ := Γ)) (by
    rintro r ⟨i, j, hij, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    have h := actPerm_comm (Γ := Γ) hij
    calc
      actPerm i * actPerm j * (actPerm i)⁻¹ * (actPerm j)⁻¹
          = (actPerm j * actPerm i) * (actPerm i)⁻¹ * (actPerm j)⁻¹ := by rw [h]
      _ = 1 := by group)

lemma rho_evalL (a : Letter m) (t : RTrace Γ) : rho (evalL Γ a) t = act a t := by
  cases a with
  | mk i b =>
    cases b
    · simp only [evalL, Bool.false_eq_true, ↓reduceIte, map_inv, rho, PresentedGroup.toGroup.of]
      rfl
    · simp only [evalL, ↓reduceIte, rho, PresentedGroup.toGroup.of]
      rfl

lemma eval_rho (g : Artin Γ) (t : RTrace Γ) : eval (rho g t).1 = g * eval t.1 := by
  let H : Subgroup (Artin Γ) :=
    { carrier := {g | ∀ t : RTrace Γ, eval (rho g t).1 = g * eval t.1}
      one_mem' := fun t => by simp
      mul_mem' := fun {g h} hg hh t => by
        rw [map_mul, Equiv.Perm.mul_apply, hg, hh, mul_assoc]
      inv_mem' := fun {g} hg t => by
        have h := hg (rho g⁻¹ t)
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h
        exact eq_inv_mul_of_mul_eq h.symm }
  have hmem : g ∈ H := PresentedGroup.generated_by (relators Γ) H (fun i t => by
    have : PresentedGroup.of (rels := relators Γ) i = evalL Γ (i, true) := rfl
    rw [this, rho_evalL, eval_act]) g
  exact hmem t

lemma rho_eval_one (t : RTrace Γ) : rho (eval t.1) ⟨1, reduced_one⟩ = t := by
  suffices ∀ n (t : RTrace Γ), length t.1 = n → rho (eval t.1) ⟨1, reduced_one⟩ = t by
    exact this (length t.1) t rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    have ht1 : t.1 = 1 := eq_one_of_length_eq_zero ht
    apply Subtype.ext
    simp [ht1]
  | succ n ih =>
    intro t ht
    have hne : t.1 ≠ 1 := fun h1 => by simp [h1] at ht
    rcases exists_cons_of_ne_one hne with ⟨a, u, hu⟩
    have hu_red : Reduced u := reduced_right (hu ▸ t.2)
    have hu_len : length u = n := by
      have := congrArg length hu
      simp only [length_mul, length_single] at this
      omega
    have hih := ih ⟨u, hu_red⟩ hu_len
    have hnot : ¬ ∃ v, u = single (invL a) * v := by
      rintro ⟨v, rfl⟩
      exact t.2 1 v a (by simpa [mul_assoc] using hu)
    apply Subtype.ext
    calc
      (rho (eval t.1) ⟨1, reduced_one⟩).1
          = (rho (evalL Γ a * eval u) ⟨1, reduced_one⟩).1 := by rw [hu, map_mul, eval_single]
      _ = (rho (evalL Γ a) (rho (eval u) ⟨1, reduced_one⟩)).1 := by
            rw [map_mul, Equiv.Perm.mul_apply]
      _ = (act a ⟨u, hu_red⟩).1 := by rw [hih, rho_evalL]
      _ = single a * u := act_of_not_prefix hnot
      _ = t.1 := hu.symm

noncomputable def rtraceEquiv : RTrace Γ ≃ Artin Γ where
  toFun t := eval t.1
  invFun g := rho g ⟨1, reduced_one⟩
  left_inv t := rho_eval_one t
  right_inv g := by simpa using eval_rho g ⟨1, reduced_one⟩

lemma eval_injective_on_reduced {u v : Trace Γ} (hu : Reduced u) (hv : Reduced v)
    (h : eval u = eval v) : u = v :=
  congrArg Subtype.val (rtraceEquiv.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) h)

noncomputable def nf (g : Artin Γ) : Trace Γ := (rtraceEquiv.symm g).1

lemma nf_reduced (g : Artin Γ) : Reduced (nf (Γ := Γ) g) := (rtraceEquiv.symm g).2

@[simp] lemma eval_nf (g : Artin Γ) : eval (nf (Γ := Γ) g) = g := rtraceEquiv.apply_symm_apply g

lemma nf_eval_of_reduced {t : Trace Γ} (ht : Reduced t) : nf (eval t) = t :=
  eval_injective_on_reduced (nf_reduced _) ht (eval_nf _)

@[simp] lemma nf_one : nf (Γ := Γ) 1 = 1 :=
  nf_eval_of_reduced reduced_one

lemma nf_inv (g : Artin Γ) : nf (g⁻¹) = inv (nf (Γ := Γ) g) := by
  apply eval_injective_on_reduced (nf_reduced _) (reduced_inv (nf_reduced g))
  simp

noncomputable def wordLen (g : Artin Γ) : ℕ := length (nf (Γ := Γ) g)

@[simp] lemma wordLen_one : wordLen (Γ := Γ) 1 = 0 := by simp [wordLen]

lemma wordLen_eq_zero_iff {g : Artin Γ} : wordLen (Γ := Γ) g = 0 ↔ g = 1 := by
  constructor
  · intro h
    have hnf : nf (Γ := Γ) g = 1 := eq_one_of_length_eq_zero h
    rw [← eval_nf g, hnf, map_one]
  · rintro rfl; simp

@[simp] lemma wordLen_inv (g : Artin Γ) : wordLen (Γ := Γ) g⁻¹ = wordLen g := by
  simp [wordLen, nf_inv]

lemma wordLen_evalL (a : Letter m) : wordLen (evalL Γ a) = 1 := by
  have : nf (evalL Γ a) = single a := by
    rw [← eval_single]
    exact nf_eval_of_reduced (reduced_single a)
  simp [wordLen, this]

lemma evalL_ne_one (a : Letter m) : evalL Γ a ≠ 1 := by
  intro h
  have := wordLen_evalL (Γ := Γ) a
  rw [h, wordLen_one] at this
  exact Nat.zero_ne_one this

lemma wordLen_eval_of_reduced {t : Trace Γ} (ht : Reduced t) :
    wordLen (eval t) = length t := by
  rw [wordLen, nf_eval_of_reduced ht]

lemma wordLen_mul_evalL_left_le (a : Letter m) (g : Artin Γ) :
    wordLen (evalL Γ a * g) ≤ wordLen g + 1 := by
  have hact : rtraceEquiv.symm (evalL Γ a * g) = act a (rtraceEquiv.symm g) := by
    change rho (evalL Γ a * g) ⟨1, reduced_one⟩ = act a (rho g ⟨1, reduced_one⟩)
    rw [map_mul, Equiv.Perm.mul_apply, rho_evalL]
  change length (rtraceEquiv.symm (evalL Γ a * g)).1 ≤ length (rtraceEquiv.symm g).1 + 1
  rw [hact]
  by_cases h : ∃ t', (rtraceEquiv.symm g).1 = single (invL a) * t'
  · rcases h with ⟨t', ht'⟩
    rw [act_of_prefix ht', ht', length_mul, length_single]
    omega
  · rw [act_of_not_prefix h, length_mul, length_single]
    omega

lemma wordLen_eval_le (t : Trace Γ) : wordLen (eval t) ≤ length t := by
  suffices ∀ n (t : Trace Γ), length t = n → wordLen (eval t) ≤ n by
    exact this (length t) t rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [eq_one_of_length_eq_zero ht, map_one, wordLen_one]
  | succ n ih =>
    intro t ht
    have hne : t ≠ 1 := fun h1 => by simp [h1] at ht
    rcases exists_cons_of_ne_one hne with ⟨a, u, rfl⟩
    have hu : length u = n := by simp at ht; omega
    rw [map_mul, eval_single]
    exact (wordLen_mul_evalL_left_le a (eval u)).trans (Nat.add_le_add_right (ih u hu) 1)

lemma wordLen_mul_le (g h : Artin Γ) : wordLen (g * h) ≤ wordLen g + wordLen h := by
  have h1 : g * h = eval (nf g * nf h) := by simp
  rw [h1]
  simpa [wordLen] using wordLen_eval_le (nf g * nf h)

lemma wordLen_pow_le (g : Artin Γ) (n : ℕ) : wordLen (g ^ n) ≤ n * wordLen g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (wordLen_mul_le (g ^ n) g).trans (Nat.add_le_add_right ih _)

/-- Exact cancellation decomposition for the product of two reduced traces. -/
theorem reduce_mul_reduced {u v : Trace Γ} (hu : Reduced u) (hv : Reduced v) :
    ∃ u' p v' : Trace Γ, u = u' * inv p ∧ v = p * v' ∧ Reduced (u' * v') := by
  suffices ∀ n (u v : Trace Γ), length u = n → Reduced u → Reduced v →
      ∃ u' p v' : Trace Γ, u = u' * inv p ∧ v = p * v' ∧ Reduced (u' * v') by
    exact this (length u) u v rfl hu hv
  intro n
  induction n with
  | zero =>
    intro u v hu0 _ hv
    rw [eq_one_of_length_eq_zero hu0]
    exact ⟨1, 1, v, by simp, by simp, by simpa using hv⟩
  | succ n ih =>
    intro u v hulen hu hv
    have hune : u ≠ 1 := fun h1 => by simp [h1] at hulen
    rcases exists_snoc_of_ne_one hune with ⟨u₁, a, rfl⟩
    have hu₁_len : length u₁ = n := by simp at hulen; omega
    have hu₁_red : Reduced u₁ := reduced_left hu
    by_cases hp : ∃ v₁, v = single (invL a) * v₁
    · rcases hp with ⟨v₁, rfl⟩
      have hv₁_red : Reduced v₁ := reduced_right hv
      rcases ih u₁ v₁ hu₁_len hu₁_red hv₁_red with ⟨u', p₁, v', rfl, rfl, hred⟩
      refine ⟨u', single (invL a) * p₁, v', ?_, ?_, hred⟩
      · simp [mul_assoc]
      · simp [mul_assoc]
    · have hav_red : Reduced (single a * v) := reduced_mul_single_left hv hp
      rcases ih u₁ (single a * v) hu₁_len hu₁_red hav_red with ⟨u', p, w', rfl, hpw, hred⟩
      rcases mul_eq_single_mul hpw.symm with ⟨p₁, rfl, hv'⟩ | ⟨hcomm, v', rfl, hv'⟩
      · exfalso
        exact hu (u' * inv p₁) 1 (invL a) (by
          simp [inv_mul, inv_single, invL_invL, mul_assoc])
      · have hcomm_inv : CommTrace a (inv p) := commTrace_inv_iff.mpr hcomm
        have hpa : single a * inv p = inv p * single a := single_mul_eq_mul_single hcomm_inv
        refine ⟨u' * single a, p, v', ?_, hv', ?_⟩
        · calc
            u' * inv p * single a = u' * (inv p * single a) := mul_assoc _ _ _
            _ = u' * (single a * inv p) := by rw [← hpa]
            _ = (u' * single a) * inv p := (mul_assoc _ _ _).symm
        · simpa [mul_assoc] using hred

/-- Exact characterization of adjacency in `standardGraph Γ`. -/
lemma standardGraph_adj_iff (x y : Artin Γ) :
    (standardGraph Γ).Adj x y ↔ ∃ a : Letter m, y = x * evalL Γ a := by
  unfold standardGraph
  rw [SimpleGraph.mulCayley_adj']
  constructor
  · rintro ⟨_, g, ⟨i, rfl⟩, hxy | hxy⟩
    · exact ⟨(i, true), hxy.symm⟩
    · refine ⟨(i, false), ?_⟩
      simp only [evalL, Bool.false_eq_true, ↓reduceIte]
      exact eq_mul_inv_of_mul_eq hxy.symm
  · rintro ⟨⟨i, b⟩, rfl⟩
    refine ⟨?_, PresentedGroup.of i, ⟨i, rfl⟩, ?_⟩
    · intro h
      have h1 : evalL Γ (i, b) = 1 := by
        simpa using congrArg (x⁻¹ * ·) h.symm
      exact evalL_ne_one (i, b) h1
    · cases b
      · right
        simp [evalL]
      · left
        simp [evalL]

lemma exists_walk_length_eq_wordLen (x y : Artin Γ) :
    ∃ p : (standardGraph Γ).Walk x y, p.length = wordLen (x⁻¹ * y) := by
  suffices ∀ n (x y : Artin Γ), wordLen (x⁻¹ * y) = n →
      ∃ p : (standardGraph Γ).Walk x y, p.length = n by
    exact this (wordLen (x⁻¹ * y)) x y rfl
  intro n
  induction n with
  | zero =>
    intro x y h0
    have hxy : x⁻¹ * y = 1 := wordLen_eq_zero_iff.mp h0
    have : x = y := eq_of_inv_mul_eq_one hxy
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro x y hn
    have hne : nf (Γ := Γ) (x⁻¹ * y) ≠ 1 := fun h1 => by simp [wordLen, h1] at hn
    rcases exists_cons_of_ne_one hne with ⟨a, u, hu⟩
    have hu_red : Reduced u := reduced_right (hu ▸ nf_reduced (x⁻¹ * y))
    have hu_len : length u = n := by
      have := congrArg length hu
      simp only [length_mul, length_single] at this
      change wordLen (x⁻¹ * y) = 1 + length u at this
      omega
    let z : Artin Γ := x * evalL Γ a
    have hadj : (standardGraph Γ).Adj x z := (standardGraph_adj_iff x z).mpr ⟨a, rfl⟩
    have hzy : z⁻¹ * y = eval u := by
      have h1 : x⁻¹ * y = evalL Γ a * eval u := by
        rw [← eval_nf (x⁻¹ * y), hu, map_mul, eval_single]
      calc
        z⁻¹ * y = (evalL Γ a)⁻¹ * (x⁻¹ * y) := by simp [z, mul_assoc]
        _ = (evalL Γ a)⁻¹ * (evalL Γ a * eval u) := by rw [h1]
        _ = eval u := inv_mul_cancel_left _ _
    have hzy_len : wordLen (z⁻¹ * y) = n := by
      rw [hzy, wordLen_eval_of_reduced hu_red, hu_len]
    rcases ih z y hzy_len with ⟨q, hq⟩
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

lemma wordLen_le_walk_length {x y : Artin Γ} (p : (standardGraph Γ).Walk x y) :
    wordLen (x⁻¹ * y) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x z y hadj q ih =>
    rcases (standardGraph_adj_iff x z).mp hadj with ⟨a, rfl⟩
    have h1 : x⁻¹ * y = evalL Γ a * ((x * evalL Γ a)⁻¹ * y) := by group
    rw [h1]
    exact (wordLen_mul_evalL_left_le a _).trans (Nat.add_le_add_right ih 1)

lemma standardGraph_connected : (standardGraph Γ).Connected := by
  refine ⟨fun x y => ?_⟩
  rcases exists_walk_length_eq_wordLen (Γ := Γ) x y with ⟨p, _⟩
  exact ⟨p⟩

/-- Exact formula for Cayley graph distance in `Artin Γ`. -/
theorem dist_eq_wordLen (x y : Artin Γ) :
    (standardGraph Γ).dist x y = wordLen (x⁻¹ * y) := by
  apply le_antisymm
  · rcases exists_walk_length_eq_wordLen (Γ := Γ) x y with ⟨p, hp⟩
    exact hp ▸ SimpleGraph.dist_le p
  · rcases (standardGraph_connected (Γ := Γ)).exists_walk_length_eq_dist x y with ⟨p, hp⟩
    exact hp ▸ wordLen_le_walk_length p

lemma dist_mul_left (h x y : Artin Γ) :
    (standardGraph Γ).dist (h * x) (h * y) = (standardGraph Γ).dist x y := by
  rw [dist_eq_wordLen, dist_eq_wordLen]
  congr 1
  group

end Trace

end TraceMonoid

section MinSetConvexity

variable {m : ℕ} {Γ : SimpleGraph (Fin m)}

open Trace

def CycRed (c : Trace Γ) : Prop :=
  Reduced c ∧ ∀ a : Letter m, ¬ ((∃ u, c = single a * u) ∧ (∃ v, c = v * single (invL a)))

lemma startsWith_of_pow {c : Trace Γ} {a : Letter m} {n : ℕ}
    (h : ∃ w, c ^ n = single a * w) : ∃ u, c = single a * u := by
  induction n with
  | zero =>
    rcases h with ⟨w, hw⟩
    have := congrArg length hw
    simp at this
    omega
  | succ n ih =>
    rcases h with ⟨w, hw⟩
    rw [pow_succ'] at hw
    rcases mul_eq_single_mul hw with ⟨u, hu, _⟩ | ⟨_, w', hw', _⟩
    · exact ⟨u, hu⟩
    · exact ih ⟨w', hw'⟩

lemma endsWith_of_pow {c : Trace Γ} {a : Letter m} {n : ℕ}
    (h : ∃ w, c ^ n = w * single a) : ∃ v, c = v * single a := by
  rcases h with ⟨w, hw⟩
  have hinv : (inv c) ^ n = single (invL a) * inv w := by
    rw [← inv_pow, hw, inv_mul, inv_single]
  rcases startsWith_of_pow ⟨inv w, hinv⟩ with ⟨u, hu⟩
  refine ⟨inv u, ?_⟩
  have := congrArg inv hu
  simpa using this

lemma reduced_pow_of_cycRed {c : Trace Γ} (hc : CycRed c) : ∀ n : ℕ, Reduced (c ^ n) := by
  intro n
  induction n with
  | zero => simpa using reduced_one (Γ := Γ)
  | succ n ih =>
    rw [pow_succ']
    rcases reduce_mul_reduced hc.1 ih with ⟨u', p, v', h1, h2, hred⟩
    by_cases hp : p = 1
    · rw [hp, inv_one, mul_one] at h1
      rw [hp, one_mul] at h2
      rw [← h1, ← h2] at hred
      exact hred
    · exfalso
      rcases exists_cons_of_ne_one hp with ⟨a, p', rfl⟩
      have hstart : ∃ u, c = single a * u :=
        startsWith_of_pow (n := n) ⟨p' * v', by rw [h2, mul_assoc]⟩
      have hend : ∃ v, c = v * single (invL a) :=
        ⟨u' * inv p', by simpa [mul_assoc] using h1⟩
      exact hc.2 a ⟨hstart, hend⟩

lemma inv_conj_pow {G : Type*} [Group G] (w x : G) (n : ℕ) :
    (w⁻¹ * x * w) ^ n = w⁻¹ * x ^ n * w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    group

lemma cycRed_le_conj_wordLen {c : Trace Γ} (hc : CycRed c) (w : Artin Γ) :
    length c ≤ wordLen (w⁻¹ * eval c * w) := by
  by_contra hlt
  have hlt : wordLen (w⁻¹ * eval c * w) < length c := Nat.lt_of_not_ge hlt
  set d := wordLen (w⁻¹ * eval c * w)
  set N := 2 * wordLen w + 1
  have hpow_eq : (eval c) ^ N = w * (w⁻¹ * eval c * w) ^ N * w⁻¹ := by
    rw [inv_conj_pow]
    group
  have h1 : N * length c = wordLen ((eval c) ^ N) := by
    have : (eval c) ^ N = eval (c ^ N) := (map_pow eval c N).symm
    rw [this, wordLen_eval_of_reduced (reduced_pow_of_cycRed hc N), length_pow]
  have h2 : wordLen ((eval c) ^ N) ≤ 2 * wordLen w + N * d := by
    rw [hpow_eq]
    calc
      wordLen (w * (w⁻¹ * eval c * w) ^ N * w⁻¹)
          ≤ wordLen (w * (w⁻¹ * eval c * w) ^ N) + wordLen w⁻¹ := wordLen_mul_le _ _
      _ ≤ (wordLen w + wordLen ((w⁻¹ * eval c * w) ^ N)) + wordLen w := by
            rw [wordLen_inv]
            exact Nat.add_le_add_right (wordLen_mul_le _ _) _
      _ ≤ (wordLen w + N * d) + wordLen w :=
            Nat.add_le_add_right (Nat.add_le_add_left (wordLen_pow_le _ N) _) _
      _ = 2 * wordLen w + N * d := by omega
  have h3 : N * (d + 1) ≤ N * length c := Nat.mul_le_mul_left N hlt
  rw [Nat.mul_add, mul_one] at h3
  omega

lemma prefix_of_pow_of_length_le {c P V : Trace Γ} {L : ℕ}
    (h : c ^ L * (c * c ^ L) = P * V) (hP : length P ≤ L) :
    ∃ R, c ^ L = P * R ∧ V = R * (c * c ^ L) := by
  rcases levi h with ⟨a, b, e, d, hab, hed, hPae, hVbd, hcomm⟩
  have he1 : e = 1 := by
    by_contra hne
    rcases exists_cons_of_ne_one hne with ⟨x, e', rfl⟩
    have hx_e : mem x (single x * e') := by simp
    have hx_c : mem x c := by
      have h1 : mem x (c ^ (1 + L)) := by
        rw [pow_add, pow_one, hed, mem_mul]
        exact Or.inl hx_e
      exact mem_of_mem_pow h1
    have hxb : ¬ mem x b := fun hmem => not_comm_self Γ x (hcomm x x hmem hx_e)
    have hcb : count x b = 0 := by
      by_contra hpos
      exact hxb ((mem_iff_count_pos x b).mpr (Nat.pos_of_ne_zero hpos))
    have hxc : 1 ≤ count x c := (mem_iff_count_pos x c).mp hx_c
    have hca : L ≤ count x a := by
      have hcount := congrArg (count x) hab
      rw [count_pow, count_mul, hcb, add_zero] at hcount
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * count x c := Nat.mul_le_mul_left L hxc
        _ = count x a := hcount
    have ha_len : L ≤ length a := hca.trans (count_le_length x a)
    have hP_len : length P = length a + (1 + length e') := by
      rw [hPae, length_mul, length_mul, length_single]
    omega
  subst he1
  rw [mul_one] at hPae
  rw [one_mul] at hed
  subst hPae
  exact ⟨b, hab, by rw [hVbd, hed]⟩

lemma suffix_of_pow_of_length_le {c V Q : Trace Γ} {L : ℕ}
    (h : (c ^ L * c) * c ^ L = V * inv Q) (hQ : length Q ≤ L) :
    ∃ R, c ^ L = R * inv Q ∧ V = (c ^ L * c) * R := by
  have hinv : (inv c) ^ L * (inv c * (inv c) ^ L) = Q * inv V := by
    have := congrArg inv h
    simpa [inv_mul, inv_pow, mul_assoc] using this
  rcases prefix_of_pow_of_length_le hinv hQ with ⟨R', hR', hV'⟩
  refine ⟨inv R', ?_, ?_⟩
  · have := congrArg inv hR'
    simpa [inv_pow] using this
  · have := congrArg inv hV'
    simpa [inv_pow, mul_assoc] using this

/-- Key blocking lemma: if no letter of `D` commutes with all of `M`,
then `Reduced (U * M)` and `Reduced (M * D)` imply `Reduced (U * M * D)`. -/
lemma reduced_mul_mul_of_right_blocked {U M D : Trace Γ}
    (hUM : Reduced (U * M)) (hMD : Reduced (M * D))
    (hblock : ∀ d, mem d D → ¬ CommTrace d M) :
    Reduced (U * M * D) := by
  rcases reduce_mul_reduced hUM (reduced_right hMD) with ⟨u', p, v', h1, h2, hred⟩
  by_cases hp : p = 1
  · rw [hp, inv_one, mul_one] at h1
    rw [hp, one_mul] at h2
    rw [h1, h2]
    exact hred
  · exfalso
    rcases exists_cons_of_ne_one hp with ⟨a, p', rfl⟩
    have haD : mem a D := by rw [h2]; simp
    have hinv : inv M * inv U = single a * (p' * inv u') := by
      have := congrArg inv h1
      simpa [inv_mul, mul_assoc] using this
    rcases mul_eq_single_mul hinv with ⟨m', hm', _⟩ | ⟨hcomm, _, _, _⟩
    · have hM : M = inv m' * single (invL a) := by
        have := congrArg inv hm'
        simpa using this
      exact hMD (inv m') (p' * v') (invL a) (by
        rw [hM, h2]
        simp [mul_assoc])
    · exact hblock a haD (commTrace_inv_iff.mp hcomm)

/-- Core one-step convexity lemma for the minimal displacement set of `c`. -/
lemma minSet_one_step {c w w' : Trace Γ} {s : Letter m}
    (hc : CycRed c) (hw : Reduced w) (hws : w = single s * w')
    (hmin : wordLen ((eval w)⁻¹ * eval c * eval w) = length c) :
    wordLen ((evalL Γ s)⁻¹ * eval c * evalL Γ s) = length c := by
  by_cases hc1 : c = 1
  · subst hc1
    simp
  have hτ_pos : 1 ≤ length c := by
    by_contra h0
    exact hc1 (eq_one_of_length_eq_zero (by omega))
  by_contra hne
  have hgt : length c < wordLen ((evalL Γ s)⁻¹ * eval c * evalL Γ s) :=
    lt_of_le_of_ne (cycRed_le_conj_wordLen hc (evalL Γ s)) (Ne.symm hne)
  -- (H1): c does not start with s
  have hH1 : ∀ k : ℕ, ¬ ∃ u, c ^ k = single s * u := by
    intro k hk
    rcases startsWith_of_pow hk with ⟨u, rfl⟩
    have hle : wordLen ((evalL Γ s)⁻¹ * eval (single s * u) * evalL Γ s) ≤
        length (single s * u) := by
      have heq : (evalL Γ s)⁻¹ * eval (single s * u) * evalL Γ s = eval (u * single s) := by
        simp
      rw [heq]
      calc wordLen (eval (u * single s)) ≤ length (u * single s) := wordLen_eval_le _
        _ = length (single s * u) := by simp [Nat.add_comm]
    omega
  -- (H2): c does not end with invL s
  have hH2 : ∀ k : ℕ, ¬ ∃ v, c ^ k = v * single (invL s) := by
    intro k hk
    rcases endsWith_of_pow hk with ⟨v, rfl⟩
    have hle : wordLen ((evalL Γ s)⁻¹ * eval (v * single (invL s)) * evalL Γ s) ≤
        length (v * single (invL s)) := by
      have heq :
          (evalL Γ s)⁻¹ * eval (v * single (invL s)) * evalL Γ s = eval (single (invL s) * v) := by
        simp [evalL_invL, mul_assoc]
      rw [heq]
      calc wordLen (eval (single (invL s) * v)) ≤ length (single (invL s) * v) := wordLen_eval_le _
        _ = length (v * single (invL s)) := by simp [Nat.add_comm]
    omega
  -- (H3): s does not commute with all of c
  have hH3 : ¬ CommTrace s c := by
    intro hcomm
    have hsc : single s * c = c * single s := single_mul_eq_mul_single hcomm
    have heq : (evalL Γ s)⁻¹ * eval c * evalL Γ s = eval c := by
      have : evalL Γ s * eval c = eval c * evalL Γ s := by
        simpa [map_mul, eval_single] using congrArg eval hsc
      rw [mul_assoc, ← this]
      group
    rw [heq, wordLen_eval_of_reduced hc.1] at hgt
    exact lt_irrefl _ hgt
  set L := length w
  set N := 2 * L + 1
  have hcN_split : c ^ N = c ^ L * (c * c ^ L) := by
    have : N = L + (1 + L) := by omega
    rw [this, pow_add, pow_add, pow_one]
  have hcN_split2 : c ^ N = (c ^ L * c) * c ^ L := by
    rw [hcN_split, mul_assoc]
  have hcN_red : Reduced (c ^ N) := reduced_pow_of_cycRed hc N
  -- Left reduction: inv w * c ^ N
  rcases reduce_mul_reduced (reduced_inv hw) hcN_red with ⟨U₁, P, V₁, hU₁P, hPV₁, hU₁V₁_red⟩
  have hP_le : length P ≤ L := by
    have := congrArg length hU₁P
    simp only [length_inv, length_mul] at this
    omega
  rcases prefix_of_pow_of_length_le (hcN_split.symm.trans hPV₁) hP_le with ⟨R₁, hR₁, hV₁_eq⟩
  have hw_PU₁ : P * inv U₁ = single s * w' := by
    have := congrArg inv hU₁P
    simpa [inv_mul, hws] using this.symm
  have hP_s : CommTrace s P ∧ ∃ U₁', inv U₁ = single s * inv U₁' ∧ w' = P * inv U₁' := by
    rcases mul_eq_single_mul hw_PU₁ with ⟨P', rfl, _⟩ | ⟨hcomm, u, hu, hw'⟩
    · exfalso
      exact hH1 N ⟨P' * V₁, by rw [hPV₁, mul_assoc]⟩
    · exact ⟨hcomm, inv u, by simpa using hu, by simpa using hw'⟩
  rcases hP_s with ⟨hcomm_sP, U₁', hinvU₁, hw'_P⟩
  -- Right reduction: c ^ N * w
  rcases reduce_mul_reduced hcN_red hw with ⟨V₂, Q, W₂, hV₂Q, hQW₂, hV₂W₂_red⟩
  have hQ_le : length Q ≤ L := by
    have := congrArg length hQW₂
    simp only [length_mul] at this
    omega
  rcases suffix_of_pow_of_length_le (hcN_split2.symm.trans hV₂Q) hQ_le with ⟨R₂, hR₂, hV₂_eq⟩
  have hQ_s : CommTrace s Q ∧ ∃ W₂', W₂ = single s * W₂' ∧ w' = Q * W₂' := by
    rcases mul_eq_single_mul (hQW₂.symm.trans hws) with ⟨Q', rfl, _⟩ | ⟨hcomm, W₂', hW₂', hw'⟩
    · exfalso
      exact hH2 N ⟨V₂ * inv Q', by rw [hV₂Q, inv_mul, inv_single, mul_assoc]⟩
    · exact ⟨hcomm, W₂', hW₂', hw'⟩
  rcases hQ_s with ⟨hcomm_sQ, W₂', hW₂_eq, hw'_Q⟩
  -- Levi on P * inv U₁' = Q * W₂'
  rcases levi (hw'_P.symm.trans hw'_Q) with ⟨A, P₁, Q₁, Z', hPA, hU₁'Q₁, hQA, hW₂'P₁, hcomm_P₁Q₁⟩
  have hA1 : A = 1 := by
    by_contra hAne
    rcases exists_cons_of_ne_one hAne with ⟨a, A', rfl⟩
    have hstart : ∃ u, c = single a * u :=
      startsWith_of_pow (n := N) ⟨A' * P₁ * V₁, by rw [hPV₁, hPA]; simp [mul_assoc]⟩
    have hend : ∃ v, c = v * single (invL a) :=
      endsWith_of_pow (n := N) ⟨V₂ * inv (A' * Q₁), by
        rw [hV₂Q, hQA, mul_assoc, inv_mul, inv_single, mul_assoc]⟩
    exact hc.2 a ⟨hstart, hend⟩
  subst hA1
  rw [one_mul] at hPA hQA
  subst hPA; subst hQA
  -- Commutation identities among P, Q, s
  have hPQ : P * Q = Q * P := mul_comm_of_commTraces hcomm_P₁Q₁
  have hsP : single s * P = P * single s := single_mul_eq_mul_single hcomm_sP
  have hsQ : single s * Q = Q * single s := single_mul_eq_mul_single hcomm_sQ
  have hU₁_eq : U₁ = inv Z' * inv Q * single (invL s) := by
    have h1 : U₁ = U₁' * single (invL s) := by
      have := congrArg inv hinvU₁
      simpa [Trace.inv_inv, inv_mul, inv_single] using this
    have h2 : U₁' = inv Z' * inv Q := by
      have := congrArg inv hU₁'Q₁
      simpa [Trace.inv_inv, inv_mul] using this
    rw [h1, h2]
  -- Middle block M and total block B
  set M := R₁ * c * R₂
  have hV₁_M : V₁ = M * inv Q := by
    rw [hV₁_eq, hR₂]
    simp [M, mul_assoc]
  have hV₂_M : V₂ = P * M := by
    rw [hV₂_eq, hR₁]
    simp [M, mul_assoc]
  have hcN_M : c ^ N = P * M * inv Q := by
    rw [hPV₁, hV₁_M]
    simp [mul_assoc]
  have hM_len : length P + length M + length Q = N * length c := by
    have := congrArg length hcN_M
    simp only [length_pow, length_mul, length_inv] at this
    omega
  set B := inv Q * single (invL s) * M * single s * P
  have hB_len : length B = N * length c + 2 := by
    simp only [B, length_mul, length_inv, length_single]
    omega
  -- Prove Reduced (inv Z' * B) using right-blocked lemma
  have hUM_red : Reduced ((inv Z' * inv Q * single (invL s)) * M) := by
    have h1 : U₁ * V₁ = ((inv Z' * inv Q * single (invL s)) * M) * inv Q := by
      rw [hU₁_eq, hV₁_M]; simp [mul_assoc]
    exact reduced_left (h1 ▸ hU₁V₁_red)
  have hMD_red : Reduced (M * (single s * P)) := by
    have h1 : V₂ * W₂ = P * (M * (single s * P)) * Z' := by
      rw [hV₂_M, hW₂_eq, hW₂'P₁]; simp [mul_assoc]
    exact reduced_right (reduced_left (h1 ▸ hV₂W₂_red))
  have hblock : ∀ d, mem d (single s * P) → ¬ CommTrace d M := by
    intro d hd hcommM
    have hcomm_c : CommTrace d c := fun b hb => hcommM b (by simp [M, hb])
    rw [mem_mul, mem_single] at hd
    rcases hd with rfl | hdP
    · exact hH3 hcomm_c
    · have hdc : mem d c := mem_of_mem_pow (n := L) (by rw [hR₁]; simp [hdP])
      exact not_comm_self Γ d (hcomm_c d hdc)
  have hZB_red : Reduced (inv Z' * B) := by
    have h1 := reduced_mul_mul_of_right_blocked hUM_red hMD_red hblock
    simpa [B, mul_assoc] using h1
  have hZ'_red : Reduced Z' := by
    have h1 : w = Q * single s * P * Z' := by
      rw [hQW₂, hW₂_eq, hW₂'P₁]; simp [mul_assoc]
    exact reduced_right (h1 ▸ hw)
  -- Express (eval w)⁻¹ * eval (c ^ N) * eval w as eval (inv Z' * B * Z')
  have hw_1 : w = P * single s * Q * Z' := by
    rw [hws, hw'_P, hU₁'Q₁]
    calc
      single s * (P * (Q * Z')) = (single s * P) * (Q * Z') := (mul_assoc _ _ _).symm
      _ = (P * single s) * (Q * Z') := by rw [hsP]
      _ = P * single s * Q * Z' := by simp [mul_assoc]
  have hw_2 : w = Q * single s * P * Z' := by
    rw [hQW₂, hW₂_eq, hW₂'P₁]; simp [mul_assoc]
  have hconj_eval :
      (eval w)⁻¹ * eval (c ^ N) * eval w = eval (inv Z' * B * Z') := by
    have hinvw : (eval w)⁻¹ = eval (inv Z' * inv Q * single (invL s)) * (eval P)⁻¹ := by
      rw [← eval_inv, hw_1]
      simp [inv_mul, mul_assoc]
    have hcN_e : eval (c ^ N) = eval P * eval M * (eval Q)⁻¹ := by
      rw [hcN_M]; simp [mul_assoc]
    have hw_e : eval w = eval Q * eval (single s * P * Z') := by
      rw [hw_2]; simp [mul_assoc]
    rw [hinvw, hcN_e, hw_e]
    simp only [B, map_mul, eval_inv, eval_single, mul_assoc, inv_mul_cancel_left]
  -- Lower bound via reduce_mul_reduced on (inv Z' * B) and Z'
  rcases reduce_mul_reduced hZB_red hZ'_red with ⟨u', p, v', hZB_eq, hZ'_eq, huv_red⟩
  have hlower : length B ≤ wordLen (eval (inv Z' * B * Z')) := by
    have hev : eval (inv Z' * B * Z') = eval (u' * v') := by
      rw [hZB_eq, hZ'_eq]
      simp [mul_assoc]
    rw [hev, wordLen_eval_of_reduced huv_red, length_mul u' v']
    have hlen1 : length Z' + length B = length u' + length p := by
      calc
        length Z' + length B = length (inv Z' * B) := by rw [length_mul (inv Z') B, length_inv Z']
        _ = length (u' * inv p) := congrArg length hZB_eq
        _ = length u' + length p := by rw [length_mul u' (inv p), length_inv p]
    have hlen2 : length Z' = length p + length v' := by
      calc
        length Z' = length (p * v') := congrArg length hZ'_eq
        _ = length p + length v' := length_mul p v'
    omega
  -- Upper bound via N * hmin
  have hupper : wordLen (eval (inv Z' * B * Z')) ≤ N * length c := by
    rw [← hconj_eval, map_pow, ← inv_conj_pow]
    calc
      wordLen (((eval w)⁻¹ * eval c * eval w) ^ N)
          ≤ N * wordLen ((eval w)⁻¹ * eval c * eval w) := wordLen_pow_le _ N
      _ = N * length c := by rw [hmin]
  omega

/-- Full convexity of the global minimal displacement set `MinSet g τ`. -/
theorem minSet_convex (g : Artin Γ) (τ : ℕ)
    (hmin_global : ∀ v : Artin Γ, τ ≤ (standardGraph Γ).dist v (g * v))
    {x y z : Artin Γ}
    (hx : (standardGraph Γ).dist x (g * x) = τ)
    (hy : (standardGraph Γ).dist y (g * y) = τ)
    (hgeo : (standardGraph Γ).dist x z + (standardGraph Γ).dist z y =
      (standardGraph Γ).dist x y) :
    (standardGraph Γ).dist z (g * z) = τ := by
  suffices ∀ d (x y z : Artin Γ),
      (standardGraph Γ).dist x y = d →
      (standardGraph Γ).dist x (g * x) = τ →
      (standardGraph Γ).dist y (g * y) = τ →
      (standardGraph Γ).dist x z + (standardGraph Γ).dist z y = d →
      (standardGraph Γ).dist z (g * z) = τ by
    exact this ((standardGraph Γ).dist x y) x y z rfl hx hy hgeo
  intro d
  induction d with
  | zero =>
    intro x y z hd hx _ hgeo
    have hxz : (standardGraph Γ).dist x z = 0 := by omega
    have : x = z := (standardGraph_connected (Γ := Γ)).dist_eq_zero_iff.mp hxz
    subst this
    exact hx
  | succ d ih =>
    intro x y z hd hx hy hgeo
    by_cases hxz : (standardGraph Γ).dist x z = 0
    · have : x = z := (standardGraph_connected (Γ := Γ)).dist_eq_zero_iff.mp hxz
      subst this
      exact hx
    -- Take first step x₁ along a shortest path from x to z
    have hxz_ne : nf (Γ := Γ) (x⁻¹ * z) ≠ 1 := by
      intro h1
      rw [dist_eq_wordLen, wordLen, h1, length_one] at hxz
      exact hxz rfl
    rcases exists_cons_of_ne_one hxz_ne with ⟨s, u, hu⟩
    let x₁ : Artin Γ := x * evalL Γ s
    have hxx₁ : (standardGraph Γ).dist x x₁ = 1 := by
      rw [dist_eq_wordLen]
      simpa [x₁] using wordLen_evalL (Γ := Γ) s
    have hx₁z : (standardGraph Γ).dist x₁ z + 1 = (standardGraph Γ).dist x z := by
      rw [dist_eq_wordLen, dist_eq_wordLen]
      have hu_red : Reduced u := reduced_right (hu ▸ nf_reduced (x⁻¹ * z))
      have h1 : x₁⁻¹ * z = eval u := by
        have h2 : x⁻¹ * z = evalL Γ s * eval u := by
          rw [← eval_nf (x⁻¹ * z), hu, map_mul, eval_single]
        calc
          x₁⁻¹ * z = (evalL Γ s)⁻¹ * (x⁻¹ * z) := by simp [x₁, mul_assoc]
          _ = (evalL Γ s)⁻¹ * (evalL Γ s * eval u) := by rw [h2]
          _ = eval u := inv_mul_cancel_left _ _
      rw [h1, wordLen_eval_of_reduced hu_red, wordLen, hu, length_mul, length_single]
      omega
    have hx₁y : (standardGraph Γ).dist x₁ y = d := by
      have htri1 : (standardGraph Γ).dist x y ≤
          (standardGraph Γ).dist x x₁ + (standardGraph Γ).dist x₁ y :=
        (standardGraph_connected (Γ := Γ)).dist_triangle
      have htri2 : (standardGraph Γ).dist x₁ y ≤
          (standardGraph Γ).dist x₁ z + (standardGraph Γ).dist z y :=
        (standardGraph_connected (Γ := Γ)).dist_triangle
      omega
    -- Show x₁ is on a geodesic from x to y, so nf (x⁻¹ * y) starts with s
    let c : Trace Γ := nf (x⁻¹ * g * x)
    have hc_len : length c = τ := by
      have h1 : (standardGraph Γ).dist x (g * x) = length c := by
        rw [dist_eq_wordLen]
        simp [wordLen, c, mul_assoc]
      exact h1.symm.trans hx
    have hc_cyc : CycRed c := by
      refine ⟨nf_reduced _, ?_⟩
      rintro a ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩
      have hsplit : ∃ c', c = single a * c' * single (invL a) := by
        rcases mul_eq_single_mul (hv₁.symm.trans hu₁) with ⟨c', hc', _⟩ | ⟨_, w, hw, _⟩
        · exact ⟨c', by rw [hv₁, hc']⟩
        · exfalso
          have hw0 : w = 1 := eq_one_of_length_eq_zero (by
            have := congrArg length hw; simp at this; omega)
          rw [hw0, mul_one, single_eq_single] at hw
          exact invL_ne a hw
      rcases hsplit with ⟨c', hc'⟩
      let v : Artin Γ := x * evalL Γ a
      have hv_dist : (standardGraph Γ).dist v (g * v) ≤ length c' := by
        rw [dist_eq_wordLen]
        have h1 : v⁻¹ * (g * v) = eval c' := by
          have h2 : x⁻¹ * g * x = evalL Γ a * eval c' * (evalL Γ a)⁻¹ := by
            rw [← eval_nf (x⁻¹ * g * x)]
            change eval c = _
            rw [hc']
            simp [evalL_invL, mul_assoc]
          calc
            v⁻¹ * (g * v) = (evalL Γ a)⁻¹ * (x⁻¹ * g * x) * evalL Γ a := by simp [v, mul_assoc]
            _ = (evalL Γ a)⁻¹ * (evalL Γ a * eval c' * (evalL Γ a)⁻¹) * evalL Γ a := by rw [h2]
            _ = eval c' := by group
        rw [h1]
        exact wordLen_eval_le c'
      have hge := hmin_global v
      have hcl : length c = length c' + 2 := by
        rw [hc']; simp; omega
      omega
    let w : Trace Γ := nf (x⁻¹ * y)
    have hw_starts : ∃ w', w = single s * w' := by
      have h1 : wordLen ((evalL Γ s)⁻¹ * eval w) + 1 = length w := by
        have hx₁y_eq : (standardGraph Γ).dist x₁ y = wordLen ((evalL Γ s)⁻¹ * eval w) := by
          rw [dist_eq_wordLen]
          congr 1
          simp [x₁, w, mul_assoc]
        have hxy_eq : (standardGraph Γ).dist x y = length w := by
          rw [dist_eq_wordLen]
          rfl
        omega
      by_cases hp : ∃ w', w = single s * w'
      · exact hp
      · exfalso
        have hred : Reduced (single (invL s) * w) :=
          reduced_mul_single_left (nf_reduced _) (by simpa [invL_invL] using hp)
        have h2 : wordLen ((evalL Γ s)⁻¹ * eval w) = length w + 1 := by
          have : (evalL Γ s)⁻¹ * eval w = eval (single (invL s) * w) := by
            simp [evalL_invL]
          rw [this, wordLen_eval_of_reduced hred, length_mul, length_single]
          omega
        omega
    rcases hw_starts with ⟨w', hw'⟩
    have hconj_min : wordLen ((eval w)⁻¹ * eval c * eval w) = length c := by
      have h1 : (eval w)⁻¹ * eval c * eval w = y⁻¹ * (g * y) := by
        simp only [w, c, eval_nf]
        group
      rw [h1, ← dist_eq_wordLen, hy, hc_len]
    have hx₁_min : (standardGraph Γ).dist x₁ (g * x₁) = τ := by
      have h1 : x₁⁻¹ * (g * x₁) = (evalL Γ s)⁻¹ * eval c * evalL Γ s := by
        simp only [x₁, c, eval_nf]
        group
      rw [dist_eq_wordLen, h1, minSet_one_step hc_cyc (nf_reduced _) hw' hconj_min, hc_len]
    exact ih x₁ y z hx₁y hx₁_min hy (by omega)

end MinSetConvexity

section MainProof

open Trace

lemma exists_finite_orbit_reps_of_finiteIndex
    {G : Type} [Group G] {L K : Subgroup G} (hKL : K ≤ L) (hK : K.FiniteIndex)
    {m : ℕ} {Γ : SimpleGraph (Fin m)} {φ : L →* Artin Γ}
    {C : Set (Artin Γ)}
    (hact : ∀ l : L, ∀ x ∈ C, φ l * x ∈ C)
    {F : Set (Artin Γ)} (hF : F.Finite) (hFC : F ⊆ C)
    (horb : ∀ x ∈ C, ∃ y ∈ F, ∃ l : L, φ l * y = x) :
    ∃ F_K : Set (Artin Γ), F_K.Finite ∧ F_K ⊆ C ∧
      ∀ x ∈ C, ∃ y ∈ F_K, ∃ k : K, φ ⟨k.1, hKL k.2⟩ * y = x := by
  classical
  -- Show the right-coset space of K in L is finite by mapping into G ⧸ K
  let K' : Subgroup L := K.subgroupOf L
  have hK'_fin : Finite (L ⧸ K') := by
    let f : L ⧸ K' → G ⧸ K :=
      Quotient.lift (fun l : L => (l.1 : G ⧸ K)) (fun l₁ l₂ h => by
        have h1 : l₁⁻¹ * l₂ ∈ K' := QuotientGroup.eq.mp (Quotient.sound h)
        exact QuotientGroup.eq.mpr h1)
    have hf : Function.Injective f := by
      intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun l₁ l₂ hq => ?_) hq
      have h1 : l₁.1⁻¹ * l₂.1 ∈ K := QuotientGroup.eq.mp hq
      exact QuotientGroup.eq.mpr h1
    have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    exact Finite.of_injective f hf
  -- Pick one representative l_q : L for each coset q : L ⧸ K', inverted so l = k * t
  let rep : L ⧸ K' → L := fun q => (Quotient.exists_rep q).choose
  let T : Set L := Set.range (fun q => (rep q)⁻¹)
  have hT_fin : T.Finite := Set.finite_range _
  let F_K : Set (Artin Γ) := (fun p : L × Artin Γ => φ p.1 * p.2) '' (T ×ˢ F)
  refine ⟨F_K, (hT_fin.prod hF).image _, ?_, ?_⟩
  · rintro _ ⟨⟨t, y⟩, ⟨_, hyF⟩, rfl⟩
    exact hact t y (hFC hyF)
  · intro x hx
    rcases horb x hx with ⟨y, hyF, l, rfl⟩
    let q : L ⧸ K' := QuotientGroup.mk l⁻¹
    let r : L := rep q
    have hr : (r : L ⧸ K') = QuotientGroup.mk l⁻¹ := (Quotient.exists_rep q).choose_spec
    have hmem : r⁻¹ * l⁻¹ ∈ K' := QuotientGroup.eq.mp hr
    have hk_mem : (l * r : L).1 ∈ K := by
      have h1 : (r⁻¹ * l⁻¹)⁻¹ ∈ K' := K'.inv_mem hmem
      have h2 : l * r ∈ K' := by simpa [mul_inv_rev] using h1
      exact h2
    refine ⟨φ r⁻¹ * y, ⟨(r⁻¹, y), ⟨⟨q, rfl⟩, hyF⟩, rfl⟩, ⟨(l * r).1, hk_mem⟩, ?_⟩
    have hl_eq : (⟨(l * r).1, hKL hk_mem⟩ : L) = l * r := rfl
    rw [hl_eq, map_mul, mul_assoc, ← mul_assoc (φ r), ← map_mul, mul_inv_cancel, map_one, one_mul]

lemma finite_wordLen_eq (m : ℕ) (Γ : SimpleGraph (Fin m)) (τ : ℕ) :
    {z : Artin Γ | wordLen (Γ := Γ) z = τ}.Finite := by
  let S : Set (Artin Γ) := Set.range (fun f : Fin τ → Letter m => evalW Γ (List.ofFn f))
  have hS : S.Finite := Set.finite_range _
  refine hS.subset ?_
  intro z hz
  obtain ⟨w, hw⟩ := Quotient.exists_rep (nf (Γ := Γ) z)
  have hwlen : w.length = τ := by
    have : length (mk (Γ := Γ) w) = wordLen z := by
      change length ⟦w⟧ = wordLen z
      rw [hw]
      rfl
    simpa [length_mk] using this.trans hz
  refine ⟨fun i => w.get (i.cast hwlen.symm), ?_⟩
  have hlist : List.ofFn (fun i : Fin τ => w.get (i.cast hwlen.symm)) = w := by
    apply List.ext_getElem
    · simp [hwlen]
    · intro i hi1 hi2
      simp
  dsimp only
  rw [hlist, ← eval_mk]
  change eval ⟦w⟧ = z
  rw [hw, eval_nf]

end MainProof

end MO191485H1

theorem OMA.solution : OMA.R_mo_191485_R1_H2_R1.H1 := by
  classical
  intro G _ L K hKL hK m Γ φ hφ hCC u hu
  open OMA.S_mo_191485 MO191485H1 MO191485H1.Trace in
  rcases hCC with ⟨C, hC_ne, hC_conv, hC_act, F, hF_fin, hFC, hF_orb⟩
  rcases exists_finite_orbit_reps_of_finiteIndex hKL hK hC_act hF_fin hFC hF_orb with
    ⟨F_K, hFK_fin, hFK_sub, hFK_orb⟩
  let g : Artin Γ := φ ⟨u, hKL hu⟩
  -- Find x₀ ∈ C minimizing dist x (g * x) on C
  let Dset : Set ℕ := (fun x => (standardGraph Γ).dist x (g * x)) '' C
  have hD_ne : Dset.Nonempty := hC_ne.image _
  let τ : ℕ := sInf Dset
  obtain ⟨x₀, hx₀C, hx₀_dist⟩ := Nat.sInf_mem hD_ne
  have hx₀_min : ∀ x ∈ C, τ ≤ (standardGraph Γ).dist x (g * x) :=
    fun x hx => Nat.sInf_le ⟨x, hx, rfl⟩
  -- Prove c₀ = nf (x₀⁻¹ * g * x₀) is cyclically reduced, hence τ is the global minimum!
  let c₀ : Trace Γ := nf (x₀⁻¹ * g * x₀)
  have hc₀_len : length c₀ = τ := by
    have h1 : (standardGraph Γ).dist x₀ (g * x₀) = length c₀ := by
      rw [dist_eq_wordLen]
      simp [wordLen, c₀, mul_assoc]
    exact h1.symm.trans hx₀_dist
  have hc₀_cyc : CycRed c₀ := by
    refine ⟨nf_reduced _, ?_⟩
    rintro a ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩
    have hsplit : ∃ c', c₀ = single a * c' * single (invL a) := by
      rcases mul_eq_single_mul (hv₁.symm.trans hu₁) with ⟨c', hc', _⟩ | ⟨_, w, hw, _⟩
      · exact ⟨c', by rw [hv₁, hc']⟩
      · exfalso
        have hw0 : w = 1 := eq_one_of_length_eq_zero (by
          have := congrArg length hw; simp at this; omega)
        rw [hw0, mul_one, single_eq_single] at hw
        exact invL_ne a hw
    rcases hsplit with ⟨c', hc'⟩
    let z : Artin Γ := x₀ * evalL Γ a
    have hz_in_C : z ∈ C := by
      apply hC_conv x₀ hx₀C (g * x₀) (hC_act ⟨u, hKL hu⟩ x₀ hx₀C) z
      have hd1 : (standardGraph Γ).dist x₀ z = 1 := by
        rw [dist_eq_wordLen]
        simpa [z] using wordLen_evalL (Γ := Γ) a
      have hd2 : (standardGraph Γ).dist z (g * x₀) = length c' + 1 := by
        rw [dist_eq_wordLen]
        have h1 : z⁻¹ * (g * x₀) = eval (c' * single (invL a)) := by
          have h2 : x₀⁻¹ * g * x₀ = evalL Γ a * eval (c' * single (invL a)) := by
            rw [← eval_nf (x₀⁻¹ * g * x₀)]
            change eval c₀ = _
            rw [hc']
            simp [mul_assoc]
          calc
            z⁻¹ * (g * x₀) = (evalL Γ a)⁻¹ * (x₀⁻¹ * g * x₀) := by simp [z, mul_assoc]
            _ = (evalL Γ a)⁻¹ * (evalL Γ a * eval (c' * single (invL a))) := by rw [h2]
            _ = eval (c' * single (invL a)) := inv_mul_cancel_left _ _
        have hred : Reduced (c' * single (invL a)) := by
          have hc₀_red : Reduced c₀ := nf_reduced (x₀⁻¹ * g * x₀)
          have hfull : Reduced (single a * (c' * single (invL a))) := by
            rw [← mul_assoc, ← hc']
            exact hc₀_red
          exact reduced_right hfull
        rw [h1, wordLen_eval_of_reduced hred, length_mul, length_single]
      have hcl : length c₀ = length c' + 2 := by
        rw [hc']; simp; omega
      have hx₀_d : (standardGraph Γ).dist x₀ (g * x₀) = τ := hx₀_dist
      rw [hd1, hd2, hx₀_d, ← hc₀_len, hcl]
      omega
    have hz_dist : (standardGraph Γ).dist z (g * z) ≤ length c' := by
      rw [dist_eq_wordLen]
      have h1 : z⁻¹ * (g * z) = eval c' := by
        have h2 : x₀⁻¹ * g * x₀ = evalL Γ a * eval c' * (evalL Γ a)⁻¹ := by
          rw [← eval_nf (x₀⁻¹ * g * x₀)]
          change eval c₀ = _
          rw [hc']
          simp [evalL_invL, mul_assoc]
        calc
          z⁻¹ * (g * z) = (evalL Γ a)⁻¹ * (x₀⁻¹ * g * x₀) * evalL Γ a := by simp [z, mul_assoc]
          _ = (evalL Γ a)⁻¹ * (evalL Γ a * eval c' * (evalL Γ a)⁻¹) * evalL Γ a := by rw [h2]
          _ = eval c' := by group
      rw [h1]
      exact wordLen_eval_le c'
    have hge := hx₀_min z hz_in_C
    have hcl : length c₀ = length c' + 2 := by
      rw [hc']; simp; omega
    omega
  have hmin_global : ∀ v : Artin Γ, τ ≤ (standardGraph Γ).dist v (g * v) := by
    intro v
    rw [dist_eq_wordLen, ← hc₀_len]
    have h1 : v⁻¹ * (g * v) = (x₀⁻¹ * v)⁻¹ * eval c₀ * (x₀⁻¹ * v) := by
      simp only [c₀, eval_nf]
      group
    rw [h1]
    exact cycRed_le_conj_wordLen hc₀_cyc (x₀⁻¹ * v)
  -- Define C' = C ∩ MinSet(g, τ)
  let C' : Set (Artin Γ) := {x | x ∈ C ∧ (standardGraph Γ).dist x (g * x) = τ}
  let H : Subgroup ↥(K ⊓ Subgroup.centralizer ({u} : Set G)) := ⊤
  let ψ : H →* Artin Γ :=
    { toFun := fun h => φ ⟨h.1.1, hKL h.1.2.1⟩
      map_one' := map_one φ
      map_mul' := fun a b => map_mul φ ⟨a.1.1, hKL a.1.2.1⟩ ⟨b.1.1, hKL b.1.2.1⟩ }
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have h1 := hφ hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (Subtype.val : L → G) h1
  refine ⟨H, inferInstance, m, Γ, ψ, hψ_inj, C', ⟨x₀, hx₀C, hx₀_dist⟩, ?_, ?_, ?_⟩
  · -- Convexity of C'
    intro x hx y hy z hgeo
    exact ⟨hC_conv x hx.1 y hy.1 z hgeo,
      minSet_convex g τ hmin_global hx.2 hy.2 hgeo⟩
  · -- Invariance of C' under ψ(H)
    intro h x hx
    have hcomm_u : u * h.1.1 = h.1.1 * u :=
      (Subgroup.mem_centralizer_singleton_iff.mp h.1.2.2).symm
    have hcomm_g : g * ψ h = ψ h * g := by
      have heqL : (⟨u, hKL hu⟩ : L) * ⟨h.1.1, hKL h.1.2.1⟩ = ⟨h.1.1, hKL h.1.2.1⟩ * ⟨u, hKL hu⟩ :=
        Subtype.ext hcomm_u
      have h1 := congrArg φ heqL
      rw [map_mul, map_mul] at h1
      exact h1
    refine ⟨hC_act ⟨h.1.1, hKL h.1.2.1⟩ x hx.1, ?_⟩
    calc
      (standardGraph Γ).dist (ψ h * x) (g * (ψ h * x))
          = (standardGraph Γ).dist (ψ h * x) ((g * ψ h) * x) := by rw [mul_assoc]
      _ = (standardGraph Γ).dist (ψ h * x) (ψ h * (g * x)) := by rw [hcomm_g, mul_assoc]
      _ = (standardGraph Γ).dist x (g * x) := dist_mul_left (ψ h) x (g * x)
      _ = τ := hx.2
  · -- Finite orbit representatives F' ⊆ C' via pigeonhole on F_K × Ball(τ)
    let Ball : Set (Artin Γ) := {z | wordLen (Γ := Γ) z = τ}
    have hBall_fin : Ball.Finite := finite_wordLen_eq m Γ τ
    let Pset : Set (Artin Γ × Artin Γ) :=
      {p | p ∈ F_K ×ˢ Ball ∧
        ∃ k : K, φ ⟨k.1, hKL k.2⟩ * p.1 ∈ C' ∧
          (φ ⟨k.1, hKL k.2⟩ * p.1)⁻¹ * (g * (φ ⟨k.1, hKL k.2⟩ * p.1)) = p.2}
    have hPset_fin : Pset.Finite := (hFK_fin.prod hBall_fin).subset (fun _ hp => hp.1)
    have : Finite Pset := hPset_fin.to_subtype
    let repK : Pset → K := fun p => p.2.2.choose
    let f : Pset → Artin Γ := fun p => φ ⟨(repK p).1, hKL (repK p).2⟩ * p.1.1
    refine ⟨Set.range f, Set.finite_range f, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact p.2.2.choose_spec.1
    · intro x hx
      rcases hFK_orb x hx.1 with ⟨y, hyFK, k₁, hk₁x⟩
      let z : Artin Γ := x⁻¹ * (g * x)
      have hz_ball : z ∈ Ball := by
        change wordLen (x⁻¹ * (g * x)) = τ
        rw [← dist_eq_wordLen]
        exact hx.2
      have hp_mem : (y, z) ∈ Pset :=
        ⟨⟨hyFK, hz_ball⟩, ⟨k₁, by rw [hk₁x]; exact hx, by rw [hk₁x]⟩⟩
      let p : Pset := ⟨(y, z), hp_mem⟩
      let k₂ : K := repK p
      have hk₂_spec := p.2.2.choose_spec
      have hconj_eq :
          (φ ⟨k₁.1, hKL k₁.2⟩ * y)⁻¹ * (g * (φ ⟨k₁.1, hKL k₁.2⟩ * y)) =
          (φ ⟨k₂.1, hKL k₂.2⟩ * y)⁻¹ * (g * (φ ⟨k₂.1, hKL k₂.2⟩ * y)) := by
        rw [hk₁x]
        exact hk₂_spec.2.symm
      have hcomm_phi :
          φ ⟨k₁.1 * k₂.1⁻¹, hKL (K.mul_mem k₁.2 (K.inv_mem k₂.2))⟩ * g =
          g * φ ⟨k₁.1 * k₂.1⁻¹, hKL (K.mul_mem k₁.2 (K.inv_mem k₂.2))⟩ := by
        have h1 :
            (φ ⟨k₁.1, hKL k₁.2⟩)⁻¹ * g * φ ⟨k₁.1, hKL k₁.2⟩ =
            (φ ⟨k₂.1, hKL k₂.2⟩)⁻¹ * g * φ ⟨k₂.1, hKL k₂.2⟩ := by
          have h2 :
              y⁻¹ * ((φ ⟨k₁.1, hKL k₁.2⟩)⁻¹ * g * φ ⟨k₁.1, hKL k₁.2⟩) * y =
              y⁻¹ * ((φ ⟨k₂.1, hKL k₂.2⟩)⁻¹ * g * φ ⟨k₂.1, hKL k₂.2⟩) * y := by
            simpa [mul_assoc] using hconj_eq
          exact mul_left_cancel (mul_right_cancel h2)
        have h3 :
            φ ⟨k₁.1 * k₂.1⁻¹, hKL (K.mul_mem k₁.2 (K.inv_mem k₂.2))⟩ =
            φ ⟨k₁.1, hKL k₁.2⟩ * (φ ⟨k₂.1, hKL k₂.2⟩)⁻¹ := by
          have : (⟨k₁.1 * k₂.1⁻¹, hKL (K.mul_mem k₁.2 (K.inv_mem k₂.2))⟩ : L) =
              ⟨k₁.1, hKL k₁.2⟩ * (⟨k₂.1, hKL k₂.2⟩)⁻¹ := rfl
          rw [this, map_mul, map_inv]
        rw [h3]
        calc
          φ ⟨k₁.1, hKL k₁.2⟩ * (φ ⟨k₂.1, hKL k₂.2⟩)⁻¹ * g
              = φ ⟨k₁.1, hKL k₁.2⟩ * ((φ ⟨k₂.1, hKL k₂.2⟩)⁻¹ * g * φ ⟨k₂.1, hKL k₂.2⟩) *
                  (φ ⟨k₂.1, hKL k₂.2⟩)⁻¹ := by group
          _ = φ ⟨k₁.1, hKL k₁.2⟩ * ((φ ⟨k₁.1, hKL k₁.2⟩)⁻¹ * g * φ ⟨k₁.1, hKL k₁.2⟩) *
                  (φ ⟨k₂.1, hKL k₂.2⟩)⁻¹ := by rw [← h1]
          _ = g * (φ ⟨k₁.1, hKL k₁.2⟩ * (φ ⟨k₂.1, hKL k₂.2⟩)⁻¹) := by group
      have hcomm_u : (k₁.1 * k₂.1⁻¹) * u = u * (k₁.1 * k₂.1⁻¹) := by
        have h4 :
            φ (⟨k₁.1 * k₂.1⁻¹, hKL (K.mul_mem k₁.2 (K.inv_mem k₂.2))⟩ * ⟨u, hKL hu⟩) =
            φ (⟨u, hKL hu⟩ * ⟨k₁.1 * k₂.1⁻¹, hKL (K.mul_mem k₁.2 (K.inv_mem k₂.2))⟩) := by
          rw [map_mul, map_mul]
          exact hcomm_phi
        exact congrArg (Subtype.val : L → G) (hφ h4)
      have hcent : k₁.1 * k₂.1⁻¹ ∈ Subgroup.centralizer ({u} : Set G) :=
        Subgroup.mem_centralizer_singleton_iff.mpr hcomm_u
      let h : H := ⟨⟨k₁.1 * k₂.1⁻¹, K.mul_mem k₁.2 (K.inv_mem k₂.2), hcent⟩, trivial⟩
      refine ⟨f p, ⟨p, rfl⟩, h, ?_⟩
      change φ ⟨k₁.1 * k₂.1⁻¹, hKL (K.mul_mem k₁.2 (K.inv_mem k₂.2))⟩ *
        (φ ⟨k₂.1, hKL k₂.2⟩ * y) = x
      have hmul :
          (⟨k₁.1 * k₂.1⁻¹, hKL (K.mul_mem k₁.2 (K.inv_mem k₂.2))⟩ : L) * ⟨k₂.1, hKL k₂.2⟩ =
          ⟨k₁.1, hKL k₁.2⟩ := by
        apply Subtype.ext
        simp
      rw [← mul_assoc, ← map_mul, hmul, hk₁x]
