-- Credit: @GusEllerm
-- Adapted from openai/math (Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2)
-- Source paths: lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/*, Tropical/*, Robust/*
-- Pure kernel proof terms expanded from Diagonal.Bound (no metaprogramming/tactics)

import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H1_R1
import Mathlib

private lemma ite_eq_left {α : Sort*} {c : Prop} {dec : Decidable c} {t e : α} (h : c) :
    @ite α c dec t e = t := @if_pos c dec h α t e
private lemma ite_eq_right {α : Sort*} {c : Prop} {dec : Decidable c} {t e : α} (h : ¬ c) :
    @ite α c dec t e = e := @if_neg c dec h α t e
private lemma dite_eq_left {α : Sort*} {c : Prop} {dec : Decidable c} {t : c → α} {e : ¬ c → α} (h : c) :
    @dite α c dec t e = t h := @dif_pos c dec h α t e
private lemma dite_eq_right {α : Sort*} {c : Prop} {dec : Decidable c} {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    @dite α c dec t e = e h := @dif_neg c dec h α t e
private lemma jobs_total_apply {Row A : Type*} [AddCommMonoid A] (f : Row → A) (s : Multiset Row) :
    OAT.Tensor.Diagonal.Jobs.total f s = (s.map f).sum := rfl
open Classical in
private lemma jobs_fiber_apply {Key Row : Type*} (tag : Row → Key) (s : Multiset Row) (k : Key) :
    OAT.Tensor.Diagonal.Jobs.fiber tag s k = s.filter (tag · = k) := rfl

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorGraded
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal
namespace Graded
structure Budget where
  w : ℕ
  fuel : ℕ → ℕ
  big (n : ℕ) : 4096 ≤ fuel n
  pow (n : ℕ) : fuel n ^ 32 ≤ fuel (n+1)
structure Source (σ : Type) where
  b : Budget
  inputs : Signals σ
variable {σ α β I : Type}
structure Recognize (b : Budget) (n : ℕ) (c : Codec α) : Prop where
  fast : c.Fast b.w (b.fuel n)
structure Access (S : Source σ) (n : ℕ) (c : Codec α) (x : σ → α) : Prop where
  len : c.len ≤ S.b.fuel n
  easy : c.Easy S.b.w S.inputs (S.b.fuel n) x
structure Query (S : Source σ) (n : ℕ) (P : σ → Prop) : Prop where
  test : Test S.b.w S.inputs (S.b.fuel n) P
structure Amount (S : Source σ) (n : ℕ) (x : σ → ℕ) : Prop where
  bound : ∀ s, x s ≤ 2 ^ S.b.fuel n
  digits : Digits S.b.w S.inputs (S.b.fuel n) (fun s => (x s : ℤ))
namespace Budget
variable (b : Budget) {n m : ℕ}
theorem pow' (n : ℕ) {k} (hk : k ≤ 32) : b.fuel n ^ k ≤ b.fuel (n+1) :=
  le_trans (Nat.pow_le_pow_right (by have := b.big n; omega) hk) (b.pow n)
theorem jump (n) : 4096 * b.fuel n ≤ b.fuel (n+1) := calc
  _ ≤ b.fuel n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (b.big n)
  _ ≤ _ := b.pow' n (by decide)
theorem mono : Monotone b.fuel :=
  monotone_nat_of_le_succ fun n => by have := b.jump n; omega
theorem base (n) : b.fuel 0 ≤ b.fuel n := b.mono (Nat.zero_le _)
theorem left (n m) : b.fuel n ≤ b.fuel (max n m) := b.mono (le_max_left ..)
theorem right (n m) : b.fuel m ≤ b.fuel (max n m) := b.mono (le_max_right ..)
theorem add_two (n m) :
    b.fuel n + b.fuel m + 1 ≤ b.fuel (max n m + 1) := by
  have := b.jump (max n m)
  have := b.left n m
  have := b.right n m
  have := b.big n
  omega
theorem add_three (n m l) :
    b.fuel n + b.fuel m + b.fuel l + 1 ≤ b.fuel (max n (max m l) + 1) := by
  have := b.jump (max n (max m l))
  have := b.left n (max m l)
  have := b.right n (max m l)
  have := b.left m l
  have := b.right m l
  have := b.big n
  omega
theorem square (n) : 4096 * b.fuel n ≤ b.fuel n ^ 2 := by
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (b.big n)
theorem repeat_cost {n k l} (hk : k ≤ b.fuel n) (hl : l ≤ b.fuel n ^ 2) :
    k * l ≤ b.fuel (n+1) := calc
  _ ≤ b.fuel n ^ (2+1) := by rw [pow_succ, mul_comm _ (b.fuel n)]; exact Nat.mul_le_mul hk hl
  _ ≤ _ := b.pow' n (by decide)
theorem repeats (n) {k} (hk : k ≤ b.fuel 0) :
    k * (b.fuel n + 1) ≤ b.fuel (n+1) :=
  b.repeat_cost (hk.trans (b.base n)) (by have := b.big n; have := b.square n; omega)
end Budget
variable {b : Budget} {S : Source σ} {n m l : ℕ}
variable {c : Codec α} {d : Codec β} {e : Codec I}
namespace Recognize
theorem mono (h : Recognize b n c) (le : n ≤ m) : Recognize b m c :=
  ⟨h.fast.mono (b.mono le)⟩
theorem prod (h : Recognize b n c) (g : Recognize b m d) :
    Recognize b (max n m + 1) (c.prod d) :=
  ⟨(h.fast.prod g.fast).mono (b.add_two ..)⟩
theorem array [Finite I] (h : Recognize b n c) (hI : Nat.card I ≤ b.fuel 0) :
    Recognize b (n+1) (Codec.pi (fun _ : I => c)) :=
  ⟨(Codec.Fast.pi (fun _ => h.fast)).mono (b.repeats _ hI)⟩
end Recognize
variable {P Q : σ → Prop}
namespace Query
theorem const (p : Prop) : Query S 0 (fun _ => p) := ⟨.const p⟩
theorem mono (h : Query S n P) (le : n ≤ m) : Query S m P :=
  ⟨h.test.mono (S.b.mono le)⟩
theorem congr (h : Query S n P) (he : ∀ s, P s ↔ Q s) : Query S n Q :=
  ⟨h.test.congr he⟩
theorem not (h : Query S n P) : Query S (n+1) (fun s => ¬P s) :=
  ⟨h.test.not.mono (by have := S.b.big n; have := S.b.jump n; omega)⟩
theorem and (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∧ Q s) :=
  ⟨(h.test.and g.test).mono (S.b.add_two ..)⟩
theorem or (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∨ Q s) :=
  ⟨(h.test.or g.test).mono (S.b.add_two ..)⟩
theorem imp (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s → Q s) :=
  ⟨(h.test.imp g.test).mono (S.b.add_two ..)⟩
variable [Finite I] {R : I → σ → Prop}
theorem all (hI : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (R i)) :
    Query S (n+1) (fun s => ∀ i, R i s) :=
  ⟨(Test.all (fun i => (h i).test)).mono (S.b.repeats _ hI)⟩
theorem ex (hI : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (R i)) :
    Query S (n+1) (fun s => ∃ i, R i s) :=
  ⟨(Test.ex (fun i => (h i).test)).mono (S.b.repeats _ hI)⟩
end Query
namespace Access
variable {x y : σ → α}
theorem mono (h : Access S n c x) (le : n ≤ m) : Access S m c x :=
  ⟨h.len.trans (S.b.mono le), h.easy.mono (S.b.mono le)⟩
theorem prod {z : σ → β} (h : Access S n c x) (g : Access S m d z) :
    Access S (max n m + 1) (c.prod d) (fun s => (x s, z s)) := by
  have add := S.b.add_two n m
  exact ⟨by rw [Codec.len_prod]; exact (Nat.add_le_add h.len g.len).trans (by omega),
    (h.easy.mono (by omega)).prod (g.easy.mono (by omega))⟩
theorem fst {z : σ → α × β} (h : Access S n (c.prod d) z) :
    Access S n c (fun s => (z s).1) :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.fst⟩
theorem snd {z : σ → α × β} (h : Access S n (c.prod d) z) :
    Access S n d (fun s => (z s).2) :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.snd⟩
theorem get [Finite I] {z : σ → I → α}
    (h : Access S n (Codec.pi fun _ : I => c) z) (i : I) :
    Access S n c (fun s => z s i) := by
  refine ⟨le_trans ?_ h.len, h.easy.apply i⟩
  exact Nat.card_le_card_of_injective (fun j => ⟨i, j⟩) (fun _ _ he => congrArg (fun z => z.2) he)
theorem eq (h : Access S n c x) (g : Access S m c y) :
    Query S (max n m + 1) (fun s => x s = y s) := by
  refine ⟨(h.easy.eq g.easy).mono (S.b.repeat_cost (h.len.trans (S.b.left n m)) ?_)⟩
  have := S.b.left n m
  have := S.b.right n m
  have := S.b.big n
  have := S.b.square (max n m)
  omega
theorem eq_const (h : Access S n c x) (a : α) :
    Query S (n+1) (fun s => x s = a) := by
  refine ⟨(h.easy.eq_const a).mono (S.b.repeat_cost h.len ?_)⟩
  have := S.b.big n
  have := S.b.square n
  omega
theorem ite [DecidablePred P] (h : Query S n P) (g : Access S m c x) (f : Access S l c y) :
    Access S (max n (max m l) + 1) c (fun s => if P s then x s else y s) :=
  ⟨g.len.trans (S.b.mono (by omega)), (Codec.Easy.ite h.test g.easy f.easy).mono (S.b.add_three ..)⟩
end Access
namespace Amount
variable {x y : σ → ℕ}
theorem const (k : ℕ) (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S 0 (fun _ => k) :=
  ⟨fun _ => hk, .const _⟩
theorem tiny (k : ℕ) (hk : k ≤ 4096 := by decide) : Amount S 0 (fun _ => k) :=
  const k ((hk.trans (S.b.big _)).trans Nat.lt_two_pow_self.le)
theorem mono (h : Amount S n x) (le : n ≤ m) : Amount S m x :=
  ⟨fun s => (h.bound s).trans (Nat.pow_le_pow_right (by decide) (S.b.mono le)),
    h.digits.mono (S.b.mono le)⟩
theorem ite [DecidablePred P] (h : Query S n P) (g : Amount S m x) (f : Amount S l y) :
    Amount S (max n (max m l) + 1) (fun s => if P s then x s else y s) := by
  refine ⟨fun s => ?_, ?_⟩
  · split
    · exact (g.mono (by omega)).bound s
    · exact (f.mono (by omega)).bound s
  · exact ((Digits.ite h.test g.digits f.digits).mono (S.b.add_three ..)).congr
      (fun s => by cases Decidable.em (P s) <;> simp [*])
end Amount
class Numeric : Prop where
  fin (b : Budget) (k : ℕ) (hk : k ≤ 2 ^ b.fuel 0) :
    Recognize b 1 (Codec.fin k)
  val {σ : Type} {S : Source σ} {n k : ℕ} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val)
  add {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s + y s)
  scale {σ : Type} {S : Source σ} {n : ℕ} {x : σ → ℕ} (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s)
  lt {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s < y s)
  le {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s ≤ y s)
  eq {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s = y s)
variable [Numeric]
theorem Access.val {k} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val) :=
  Numeric.val h
namespace Amount
variable {x y : σ → ℕ}
theorem scale (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s) :=
  Numeric.scale h hk
theorem add (h : Amount S n x) (g : Amount S m y) :
    Amount S (max n m + 1) (fun s => x s + y s) :=
  Numeric.add (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem lt (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s < y s) :=
  Numeric.lt (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem le (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s ≤ y s) :=
  Numeric.le (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem eq (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s = y s) :=
  Numeric.eq (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
end Amount
end Graded
end OAT.Tensor.Diagonal
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorGraded

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
noncomputable section
noncomputable section
namespace OAT.Tensor.Diagonal
namespace Graded
theorem cost {b : Budget} {n x y : ℕ}
    (hx : 4096 ≤ b.fuel n → x ≤ 32 * b.fuel n)
    (hy : 4096 ≤ b.fuel n → y ≤ 32 * b.fuel n) :
    x * y < b.fuel (n+1) := by
  have big := b.big n
  have lt : 32 * b.fuel n < b.fuel n ^ 2 := lt_of_lt_of_le (by omega) (b.square n)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt
    ((hx big).trans_lt lt) ((hy big).trans_lt lt))
  rw [←pow_add]
  exact b.pow' n (by decide)
theorem Amount.nd {σ : Type} {S : Source σ} {n : ℕ} {x} (h : Amount S n x) :
    NDigits S.b.w S.inputs (S.b.fuel n) x := h.digits
theorem Numeric.assemblyStep : Numeric where
  fin b k hk := by
    have := (Nat.clog_le_iff_le_pow (by decide)).mpr hk
    have := b.big 0
    have : 4096 * b.fuel 0 ≤ b.fuel 1 := b.jump 0
    exact ⟨(Codec.fast_fin k).mono (by omega)⟩
  val {_ _ n k x} h := by
    have len := h.len
    rw [Codec.len_fin, Nat.clog_le_iff_le_pow (by decide)] at len
    exact ⟨fun s => (x s).isLt.le.trans len, h.easy.fin_val⟩
  add {_ S n x y} h g := by
    have bd (s) : x s + y s ≤ 2 ^ (S.b.fuel n + 1) := by
      rw [pow_succ, mul_two]
      exact Nat.add_le_add (h.bound s) (g.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (h.nd.add g.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  scale {_ S n x} h {k} hk := by
    have bd (s) : k * x s ≤ 2 ^ (S.b.fuel n + S.b.fuel n) := by
      rw [pow_add]
      exact Nat.mul_le_mul
        (hk.trans (Nat.pow_le_pow_right (by decide) (S.b.base n))) (h.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      ((NDigits.const (k := 0) k).mul h.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  lt h g := ⟨(h.nd.lt g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩
  le h g := ⟨(h.nd.le g.nd _ h.bound g.bound).mono (cost (by omega) (by omega))⟩
  eq h g := ⟨(h.nd.eq g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩
end Graded
end OAT.Tensor.Diagonal
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal
namespace Codec
def port : Codec Port := Codec.fin 4
def env {α : Type} (c : Codec α) : Codec (Env α) :=
  (c.prod (Codec.pi fun _ => c.prod port)).equiv Env.equiv
variable {σ α β : Type} {c : Codec α} {w k : ℕ} {S : Signals σ} {z : σ → Env α}
@[simp] theorem len_port : port.len = 2 := by
  change Nat.card (Fin (Nat.clog 2 4)) = _
  rw [Nat.card_fin]
  decide
theorem fast_port : port.Fast w 3 := by
  simpa using Codec.fast_short (c := port) (w := w) (by rw [len_port]; omega)
theorem easy_env_iff :
    c.env.Easy w S k z ↔ c.Easy w S k (fun x => (z x).self) ∧
      ∀ i, (c.prod port).Easy w S k (fun x => (z x).nbr i) := by
  rw [env, easy_equiv_iff, easy_prod_iff, easy_pi_iff]
  rfl
theorem Easy.self (h : c.env.Easy w S k z) :
    c.Easy w S k (fun x => (z x).self) :=
  (easy_env_iff.mp h).1
theorem Easy.nbr (h : c.env.Easy w S k z) (i : Port) :
    (c.prod port).Easy w S k (fun x => (z x).nbr i) :=
  (easy_env_iff.mp h).2 i
theorem Fast.env (h : c.Fast w k) :
    c.env.Fast w (5*k+24) :=
  ((h.prod (.pi fun _ => h.prod fast_port)).equiv Env.equiv).mono (by rw [Nat.card_fin]; omega)
@[simp] theorem len_env : c.env.len = c.len + 4 * (c.len + 2) := by
  simp [env, len_pi]
end Codec
namespace Scale
abbrev mesoNames (s : Scale) := 2 ^ s.B (10^20)
abbrev mesoShrink (s : Scale) := s.B (2*gap)
abbrev mesoSize (s : Scale) := s.B (10^950)
abbrev mesoBudget (s : Scale) := s.B (10^100)
abbrev mesoWidth (s : Scale) := s.B 1000
end Scale
structure MesoScheme (s : Scale)
    extends SepScheme s.mesoNames s.mesoShrink s.mesoSize where
  codec : Codec alphabet
  fast : codec.Fast s.mesoWidth s.mesoBudget
  key_easy : (Codec.fin s.mesoNames).Easy s.mesoWidth codec.src s.mesoBudget key
  test_easy : Test s.mesoWidth (((Codec.fin s.mesoNames).prod codec).env.src) s.mesoBudget test
class HasMeso : Prop where
  scheme (s : Scale) : Nonempty (MesoScheme s)
end OAT.Tensor.Diagonal
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorFast
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal
namespace Separator.Fast
open Graded
variable {M Q t : ℕ} {σ : Type} {S : Source σ}
abbrev port := Codec.fin 4
structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)
theorem ports {b : Budget} : Nat.card Port ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
theorem trials {b : Budget} : Nat.card Trial ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
theorem stats {b : Budget} : Nat.card Round.Stat ≤ b.fuel 0 := by
  rw [Round.stat_card]; exact le_trans (by decide) (b.big _)
theorem four {b : Budget} : 4 ≤ 2 ^ b.fuel 0 :=
  le_trans (le_trans (by decide) (b.big _)) Nat.lt_two_pow_self.le
abbrev label (M : ℕ) := (Codec.fin M).prod port
abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)
abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))
abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)
abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))
abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)
abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)
variable [Numeric]
theorem recognize {b : Budget} (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) :
    Recognize b 8 (alphabet M t) := by
  have name := Numeric.fin b M (by omega)
  have v := Numeric.fin b (M+1) (by omega)
  have d := Numeric.fin b (4*M+1) room
  have tot := Numeric.fin b (M*4+1) (by omega)
  have rows := (name.prod (Numeric.fin b 4 four)).prod (tot.prod tot)
  have head := name.prod (v.prod (d.prod (name.array trials)))
  have one := head.prod (rows.array stats)
  have small : Nat.card (Fin (t+1)) ≤ b.fuel 0 := by simpa
  have small' : Nat.card (Fin t) ≤ b.fuel 0 := by rw [Nat.card_fin]; omega
  exact (name.array small).prod (one.array small')
theorem add4 {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+3) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by omega)
theorem port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨(Numeric.fin S.b 4 four).fast.len_le, .const _⟩
theorem parentTest {e : σ → Env (Parent.Label M)} (h : Info S 14 (label M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true)) :
    Query S 23 (fun s => Parent.Test (e s) (r s)) := by
  have depth := h.self.fst.val
  have up (i) := (h.nbr i).fst.val.add (.tiny 1)
  have p := h.self.snd
  have all := Query.all ports (fun i => depth.le (up i))
  have atRoot := hr.imp ((depth.eq (.tiny 0)).and (p.eq_const 0))
  have chosen := Query.all ports (fun i => (p.eq_const i).imp (depth.eq (up i)))
  have chosen' : Query S 18 (fun s =>
      Parent.depth (e s).self = Parent.depth ((e s).nbr (e s).self.2).1 + 1) := by
    refine chosen.congr ?_
    intro s
    exact ⟨fun hc => hc _ rfl, fun hc i hi => hi ▸ hc⟩
  have tie := Query.all ports (fun i =>
    (depth.eq (up i)).imp (p.val.le (port_const i).val))
  have notRoot : Query S 15 (fun s => r s = false) := hr.not.congr (by simp)
  exact (all.and (atRoot.and (notRoot.imp (chosen'.and tie)))).mono (by decide)
theorem sumTest {e : σ → Env (Round.sums M).alphabet} (h : Info S 14 (sumRow M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true))
    {w} (hw : Amount S 24 w) :
    Query S 28 (fun s => (Round.sums M).test (e s) (r s) (w s)) := by
  have labelInfo : Info S 14 (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst, fun i => (h.nbr i).fst, h.side⟩
  have read (i) : Amount S 18 (fun s => Parent.read (e s) i) := by
    have p := (h.nbr i).fst
    have sends := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact Amount.ite sends (h.nbr i).snd.fst.val (.tiny 0)
  have subtree := h.self.snd.fst
  have total := h.self.snd.snd
  have eq := subtree.val.eq (hw.add (add4 read))
  have base := hr.imp (total.val.eq subtree.val)
  have agree := Query.all ports (fun i => total.eq (h.nbr i).snd.snd)
  exact ((parentTest labelInfo hr).and eq).and (base.and agree)
theorem mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 12 ((Codec.fin M).prod c) e) :
    Info S 14 c (fun s => Block.mask (e s)) := by
  have next (i : Port) : Access S 14 (c.prod port)
      (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide), fun i => (next i).fst, fun i => (next i).snd⟩
theorem load {a} (h : Access S 12 (header M) a) (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Amount S 14 (fun s => Round.loadOf Q (a s)) :=
  ((h.snd.snd.fst.val.scale (by omega : Q ≤ 2 ^ S.b.fuel 0))).add h.snd.fst.val
theorem counts {i j a b} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a) (hj : Access S 12 (Codec.fin M) j)
    (hb : Access S 12 (header M) b)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.DartStat) :
    Query S 19 (fun u => Round.counts Q (i u) (a u) (j u) (b u) s) := by
  have target := ha.snd.snd.snd
  rcases s with _| (k|(k|k))
  · exact (Query.const True).mono (by decide)
  · exact (hj.val.lt (target.get k).val).mono (by decide)
  · exact (hj.eq (target.get k)).mono (by decide)
  · have la := load ha room
    have lb := load hb room
    have earlier := (la.lt lb).or ((lb.eq la).and (hj.val.lt hi.val))
    exact (hj.eq (target.get k)).and (earlier.and (hb.fst.eq hj))
theorem weight {e} (h : Info S 12 ((Codec.fin M).prod (header M)) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.Stat) :
    Amount S 24 (fun u => Round.weight Q (e u) s) := by
  classical
  cases s with
  | none => exact (Amount.tiny 1).mono (by decide)
  | some s =>
    have i := h.self.fst
    have j (t) := (h.nbr t).fst
    have chosen (t) := (i.eq (j t)).not.and
      (counts i h.self.snd (j t) (h.nbr t).snd room s)
    exact add4 (fun t => Amount.ite (chosen t) (.tiny 1) (.tiny 0))
theorem hit {i x d below mass} (hi : Access S 12 (Codec.fin M) i)
    (k : Trial) (hd : Amount S 12 d) (hx : Access S 12 (Codec.fin M) x)
    (hb : Amount S 12 below) (hm : Amount S 12 mass) :
    Query S 18 (fun u => Hit (i u) k (d u) (x u) (below u) (mass u)) := by
  have room : 1024 ≤ 2 ^ S.b.fuel 0 :=
    le_trans (le_trans (by decide) (S.b.big 0)) Nat.lt_two_pow_self.le
  have idx := hd.scale (k.isLt.le.trans room)
  have interval := ((hb.scale room).le idx).and (idx.lt ((hb.add hm).scale room))
  have dz := hd.eq (.tiny 0)
  exact (dz.imp (hx.eq hi)).and (dz.not.imp interval)
theorem check {i a} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ s, Amount S 12 (fun u => z u s))
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 24 (fun u => Round.Check Q (i u) (a u) (z u)) := by
  have vol := ha.snd.fst.val
  have deg := ha.snd.snd.fst.val
  have target := ha.snd.snd.snd
  have x := ha.fst
  have quant := Query.all trials fun k =>
    hit hi k deg (target.get k) (hz (some (Round.less k))) (hz (some (Round.mass k)))
  have ok (k) := (load ha room).lt ((hz (some (Round.eligible k))).scale room)
  have center := (Query.all trials (fun k => (ok k).not)).and (x.eq hi)
  have first := Query.ex trials (fun k => (ok k).and ((x.eq (target.get k)).and
    (Query.all trials (fun l => (ok l).imp (Query.const (k ≤ l))))))
  exact (vol.eq (hz none)).and ((deg.eq (hz (some none))).and (quant.and (center.or first)))
theorem roundTest {e} (h : Info S 11 (roundInput M) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 31 (fun u => Round.Test Q (e u)) := by
  have heads : Info S 12 ((Codec.fin M).prod (header M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.1)) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst,
      fun t => (h.nbr t).snd.fst.prod (h.nbr t).snd.snd.fst,
      fun t => (h.side t).mono (by decide)⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows (s : Round.Stat) : Info S 12 ((Codec.fin M).prod (sumRow M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.2 s)) :=
    ⟨h.self.snd.fst.prod (h.self.snd.snd.snd.get s),
      fun t => (h.nbr t).snd.fst.prod ((h.nbr t).snd.snd.snd.get s),
      fun t => (h.side t).mono (by decide)⟩
  have agree := Query.all ports (fun t =>
    ((heads.nbr t).fst.eq i).imp (a.eq (heads.nbr t).snd))
  have root : Query S 14 (fun u => decide ((e u).self.1 = (e u).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by decide)).congr (by simp)
  have sums := Query.all stats (fun s => sumTest (mask (rows s)) root (weight heads room s))
  have eqs := check i a
    (z := fun u s => (Round.sums M).total ((e u).self.2.2.2 s))
    (fun s => (rows s).self.snd.snd.snd.val) room
  exact agree.and (sums.and eqs)
theorem test {e} (h : Info S 9 (input M t) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (time : t ≤ S.b.fuel 0) :
    Query S 34 (fun u => Separator.Test Q (e u)) := by
  have rd (i : Fin t) : Info S 11 (roundInput M)
      (fun u => (e u).map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) :=
    ⟨h.self.fst.prod ((h.self.snd.fst.get i.castSucc).prod (h.self.snd.snd.get i)),
      fun j => (h.nbr j).fst.prod
        (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i)),
      fun j => (h.side j).mono (by decide)⟩
  have p := h.self.snd.fst
  have steps := Query.all (by simpa using time : Nat.card (Fin t) ≤ S.b.fuel 0)
    (fun i => (roundTest (rd i) room).and
      ((p.get i.succ).eq (h.self.snd.snd.get i).fst.fst))
  exact ((p.get 0).eq h.self.fst).and steps
end Separator.Fast
end OAT.Tensor.Diagonal
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorFast

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
section
section
namespace OAT.Tensor.Diagonal.BoundCore
structure G where
  n : ℕ
  b : ℕ
  t : ℕ
  c : ℕ
deriving BEq, Repr, Inhabited
def dom (a b : G) : Bool :=
  decide (a.c = 0 ∧ b.c > 0 ∨
    b.c > 0 ∧ (
      a.n < b.n ∧ a.b < (((10 ^ 200) ^ 5) ^ 5) ∧ a.t < (((10 ^ 200) ^ 5) ^ 5) ∧ a.c ≤ (((10 ^ 200) ^ 5) ^ 5) ∨
      a.n = b.n ∧ (
        a.b < b.b ∧ a.t < (((10 ^ 200) ^ 5) ^ 5) ∧ a.c ≤ (((10 ^ 200) ^ 5) ^ 5) ∨
        a.b = b.b ∧ (
          a.t < b.t ∧ a.c ≤ (((10 ^ 200) ^ 5) ^ 5) ∨
          a.t = b.t ∧ a.c < b.c))))
noncomputable section
variable (s : Scale)
def evalBundle : {f : G → ℕ // ∀ g, f g = g.c * s.T^g.t * s.B g.b * s.N^g.n} :=
  Classical.choice ⟨⟨_, fun _ => rfl⟩⟩
def v (g : G) : ℕ := (evalBundle s).val g
theorem v_eq (g : G) : v s g = g.c * s.T^g.t * s.B g.b * s.N^g.n :=
  (evalBundle s).property g
private theorem jump {x y z i j : ℕ} (h : x < z) (hy : 0 < y) (hij : i < j) :
    x * z^i < y * z^j := by
  have hz : 0 < z := Nat.zero_le _ |>.trans_lt h
  calc
    _ < z * z^i := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hz)
    _ = z^(i+1) := (pow_succ' ..).symm
    _ ≤ z^j := Nat.pow_le_pow_right hz hij
    _ ≤ _ := Nat.le_mul_of_pos_left _ hy
private theorem jumpB {x y i j : ℕ} (h : x < s.B 1) (hy : 0 < y) (hij : i < j) :
    x * s.B i < y * s.B j := by
  convert jump h hy hij using 1 <;> rw [← s.B_mul, Nat.one_mul]
private theorem auxT {t c : ℕ} (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t < s.B 1 := by
  have h := jump (hc.trans_lt s.horizon_lt_T) (Nat.zero_lt_one) (ht.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.T_small
private theorem auxN {t c b : ℕ} (hb : b < horizon) (ht : t < horizon) (hc : c ≤ horizon) :
    c * s.T^t * s.B b < s.N := by
  have h := jumpB s (auxT s ht hc) (Nat.zero_lt_one) (hb.trans_le s.far_large)
  rw [Nat.one_mul] at h
  exact h.trans s.B_far_lt_N
theorem lt_of_dom (a b : G) (h : dom a b = true) : v s a < v s b := by
  rw [v_eq, v_eq]
  have hbn : 0 < s.N ^ b.n := Nat.pow_pos s.N_pos
  have hbb : 0 < s.B b.b := s.B_pos _
  have hbt : 0 < s.T ^ b.t := Nat.pow_pos s.T_pos
  simp only [dom, decide_eq_true_eq] at h
  rw [show (((10 ^ 200) ^ 5) ^ 5 : ℕ) = horizon by rw [horizon_eq, ← pow_mul, ← pow_mul]] at h
  rcases h with ⟨hac,hbc⟩ | ⟨hbc,h⟩
  · rw [hac, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hbn
  rcases h with ⟨hn,hb,ht,hc⟩ | ⟨hn,h⟩
  · exact jump (auxN s hb ht hc) (Nat.mul_pos (Nat.mul_pos hbc hbt) hbb) hn
  rw [hn]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbn
  rcases h with ⟨hb,ht,hc⟩ | ⟨hb,h⟩
  · exact jumpB s (auxT s ht hc) (Nat.mul_pos hbc hbt) hb
  rw [hb]
  refine Nat.mul_lt_mul_of_pos_right ?_ hbb
  rcases h with ⟨ht,hc⟩ | ⟨ht,hc⟩
  · exact jump (hc.trans_lt s.horizon_lt_T) hbc ht
  rw [ht]
  exact Nat.mul_lt_mul_of_pos_right hc hbt
theorem v_lit (c : ℕ) : c = v s ⟨0,0,0,c⟩ := by simp [v_eq, s.B_zero]
theorem v_T : s.T = v s ⟨0,0,1,1⟩ := by simp [v_eq, s.B_zero]
theorem v_B (b : ℕ) : s.B b = v s ⟨0,b,0,1⟩ := by simp [v_eq]
theorem v_N : s.N = v s ⟨1,0,0,1⟩ := by simp [v_eq, s.B_zero]
def G.mul (a b : G) : G :=
  ⟨a.n + b.n, a.b + b.b, a.t + b.t, a.c * b.c⟩
theorem v_mul (a b : G) : v s (a.mul b) = v s a * v s b := by
  simp only [v_eq, G.mul, s.B_add, Nat.pow_add]
  ac_rfl
def G.pow (a : G) (k : ℕ) : G :=
  ⟨a.n * k, a.b * k, a.t * k, a.c ^ k⟩
theorem v_pow (a : G) (k : ℕ) : v s (a.pow k) = v s a ^ k := by
  simp only [v_eq, G.pow, s.B_mul, Nat.pow_mul, Nat.mul_pow]
def G.coef (a : G) (c : ℕ) : G :=
  ⟨a.n,a.b,a.t,c⟩
theorem v_add (a : G) (p q : ℕ) :
    v s (a.coef (p+q)) = v s (a.coef p) + v s (a.coef q) := by
  simp only [v_eq, G.coef, Nat.add_mul]
def R (up : Bool) (x y : ℕ) : Prop :=
  cond up (x ≤ y) (y ≤ x)
theorem R_of_eq (up : Bool) (x y : ℕ) (h : x = y) : R up x y := by
  cases up
  · exact Nat.le_of_eq h.symm
  · exact Nat.le_of_eq h
theorem R_trans (up : Bool) (x y z : ℕ) (h : R up x y) (h' : R up y z) : R up x z := by
  cases up
  · exact Nat.le_trans h' h
  · exact Nat.le_trans h h'
theorem R_mul (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (v s a)) (h' : R up y (v s b)) :
    R up (x*y) (v s (a.mul b)) := by
  rw [v_mul]
  cases up <;> exact Nat.mul_le_mul h h'
theorem R_pow (up : Bool) (x k : ℕ) (a : G)
    (h : R up x (v s a)) : R up (x^k) (v s (a.pow k)) := by
  rw [v_pow]
  cases up <;> exact Nat.pow_le_pow_left h _
theorem R_add (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (v s (a.coef p))) (h' : R up y (v s (a.coef q))) :
    R up (x+y) (v s (a.coef (p+q))) := by
  rw [v_add]
  cases up <;> exact Nat.add_le_add h h'
theorem v_zero (a : G) : 0 = v s (a.coef 0) := by simp [v_eq,G.coef]
theorem R_two (up : Bool) (x y : ℕ) (h : R up x y) : R up (2^x) (2^y) := by
  cases up <;> exact Nat.pow_le_pow_right (by decide) h
theorem L_mul (up : Bool) (x y : ℕ) (a : G) (p q : ℕ)
    (h : R up x (2^(v s (a.coef p)))) (h' : R up y (2^(v s (a.coef q)))) :
    R up (x*y) (2^(v s (a.coef (p+q)))) := by
  rw [v_add, Nat.pow_add]
  cases up <;> exact Nat.mul_le_mul h h'
theorem L_pow (up : Bool) (x y : ℕ) (a b : G)
    (h : R up x (2^(v s a))) (h' : R up y (v s b)) :
    R up (x^y) (2^(v s (a.mul b))) := by
  rw [v_mul, Nat.pow_mul]
  have pos : 0 < 2^v s a := Nat.pow_pos (by decide)
  cases up
  · exact Nat.le_trans (Nat.pow_le_pow_right pos h') (Nat.pow_le_pow_left h _)
  · exact Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right pos h')
theorem L_add (x y p : ℕ) (h : x ≤ 2^p) (h' : y ≤ 2^p) : x+y ≤ 2^(p+1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add h h'
theorem L_N : s.N = 2^(v s ⟨0,1000000,0,1⟩) := by
  rw [← v_B]
  rfl
theorem L_B (b : ℕ) : s.B b = 2^(v s ⟨0,0,1,b⟩) := by
  simp [v_eq,s.B_zero]; exact s.B_eq b
theorem L_T : s.T ≤ 2^(v s ⟨0,0,1,1⟩) := by
  rw [← v_T]
  exact Nat.le_of_lt Nat.lt_two_pow_self
theorem L_T_lo : 2^(v s ⟨0,0,0,0⟩) ≤ s.T := by
  rw [← v_lit, Nat.pow_zero]
  exact s.T_pos
theorem L_lit_lo (x z : ℕ)
    (h : decide (2^z ≤ x) = true) : 2^(v s ⟨0,0,0,z⟩) ≤ x := by
  rw [← v_lit]
  exact of_decide_eq_true h
theorem L_lit_hi (x z : ℕ)
    (h : decide (x ≤ 2^z) = true) : x ≤ 2^(v s ⟨0,0,0,z⟩) := by
  rw [← v_lit]
  exact of_decide_eq_true h
theorem L_lit_hi' (x : ℕ) : x ≤ 2^(v s ⟨0,0,0,x⟩) := by
  rw [← v_lit]
  exact Nat.lt_two_pow_self.le
theorem le_of_zeros (a b : G) :
    v s (a.coef 0) ≤ v s (b.coef 0) := by rw [← v_zero, ← v_zero]
theorem two_lt {a b : ℕ} : a < b → 2^a < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide)
end
theorem eq_B (s : Scale) {i j : ℕ} (h : i = j) : s.B i = v s ⟨0, j, 0, 1⟩ := by
  rw [h]; exact v_B s j
theorem eq_L_B (s : Scale) {i j : ℕ} (h : i = j) : s.B i = 2 ^ v s ⟨0, 0, 1, j⟩ := by
  rw [h]; exact L_B s j
theorem eq_add {a a' b b' : ℕ} (c : ℕ) (ha : a = a') (hb : b = b') (hc : a' + b' = c) : a + b = c := by rw [ha, hb, hc]
theorem eq_mul {a a' b b' : ℕ} (c : ℕ) (ha : a = a') (hb : b = b') (hc : a' * b' = c) : a * b = c := by rw [ha, hb, hc]
theorem eq_sub {a a' b b' : ℕ} (c : ℕ) (ha : a = a') (hb : b = b') (hc : a' - b' = c) : a - b = c := by rw [ha, hb, hc]
theorem eq_div {a a' b b' : ℕ} (c : ℕ) (ha : a = a') (hb : b = b') (hc : a' / b' = c) : a / b = c := by rw [ha, hb, hc]
theorem eq_max {a a' b b' : ℕ} (c : ℕ) (ha : a = a') (hb : b = b') (hc : max a' b' = c) : max a b = c := by rw [ha, hb, hc]
theorem eq_pow {a a' b b' : ℕ} (c : ℕ) (ha : a = a') (hb : b = b') (hc : a' ^ b' = c) : a ^ b = c := by rw [ha, hb, hc]
theorem eq_pow_right (a : ℕ) {b b' : ℕ} (hb : b = b') : a ^ b = a ^ b' := by rw [hb]
theorem R_of_eq_cert (up : Bool) {x y z : ℕ} (hxy : x = y) (hyz : R up y z) : R up x z := by
  rw [hxy]; exact hyz
theorem pow_split (a n k q r c : ℕ) (h1 : Nat.beq (k * q + r) n = true) (h2 : (a ^ k) ^ q * a ^ r = c) :
    a ^ n = c := by
  rw [← Nat.eq_of_beq_eq_true h1, pow_add, pow_mul, h2]
theorem eq_pow_split {a a' b b' : ℕ} (k q r c : ℕ) (ha : a = a') (hb : b = b')
    (h1 : Nat.beq (k * q + r) b' = true) (h2 : (a' ^ k) ^ q * a' ^ r = c) :
    a ^ b = c := by
  rw [ha, hb, ← Nat.eq_of_beq_eq_true h1, pow_add, pow_mul, h2]
theorem peak_eq' : peak = (10 ^ 200) ^ 5 :=
  peak_eq.trans (pow_split 10 1000 200 5 0 ((10 ^ 200) ^ 5) rfl (by simp))
theorem gap_eq' : gap = (10 ^ 200) ^ 4 * 10 ^ 100 :=
  gap_eq.trans (pow_split 10 900 200 4 100 ((10 ^ 200) ^ 4 * 10 ^ 100) rfl rfl)
theorem horizon_eq' : horizon = (10 ^ 200) ^ 25 :=
  horizon_eq.trans (pow_split 10 5000 200 25 0 ((10 ^ 200) ^ 25) rfl (by simp))
end OAT.Tensor.Diagonal.BoundCore
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore


-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
noncomputable section
noncomputable section
namespace OAT.Tensor.Diagonal
open Graded
namespace Separator.Fast
variable [Numeric]
theorem cheap {M Q t : ℕ} (b : Budget)
    (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (room' : 1024*Q ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) (k) (fuel : b.fuel 34 ≤ k) :
    (alphabet M t).Fast b.w k ∧
    (Codec.fin M).Easy b.w (alphabet M t).src k key ∧
    Diagonal.Test b.w (input M t).env.src k (Separator.Test Q) := by
  have abc := recognize room time
  refine ⟨abc.fast.mono ((b.mono (by decide)).trans fuel), ?_, ?_⟩
  · exact (Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t)
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy b.w src (b.fuel 9) id := .id _
    have recInput := (Numeric.fin b M (by omega)).prod abc
    have len := recInput.fast.len_le
    have short := ((Numeric.fin b 4 four).mono (by decide : 1 ≤ 9)).fast.len_le
    have info : Info ⟨b, src⟩ 9 (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' (Nat.le_of_lt time)).test.mono fuel
variable (s : Scale)
abbrev base := (10:ℕ)^24
def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by exact (Nat.le_trans (BoundCore.R_of_eq true 4096 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4096 }) (BoundCore.v_lit s 4096)) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 4096 } { n := 0, b := (10 ^ 24), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B base) (BoundCore.v s { n := 0, b := (10 ^ 24), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 24)))))).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]
omit [Numeric] in
theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (base * 32^0) = _
  rw [pow_zero, mul_one]
abbrev Q := s.B (10^902)
abbrev depth := (10^905) * s.T
theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by exact (Nat.le_trans (BoundCore.R_mul s true 2 s.mesoShrink { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (2 * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 } (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true (s.B (2 * gap)) (BoundCore.v s { n := 0, b := (2 * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_mul (2 * (((10 ^ 200) ^ 4) * (10 ^ 100))) (Eq.refl 2) BoundCore.gap_eq' (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (2 * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 102)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 902)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 102)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 902 200 4 102 (((10 ^ 200) ^ 4) * (10 ^ 102)) (Eq.refl true) (by norm_num))))))
  have hb : 4 * Q s ≤ 2 ^ depth s := by exact (Nat.le_trans (BoundCore.L_mul s true 4 (Q s) { n := 0, b := 0, t := 1, c := 1 } 1 (((10 ^ 200) ^ 4) * (10 ^ 102)) (BoundCore.R_trans true 4 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 })) (BoundCore.L_lit_hi s 4 2 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 1, c := 1 } (Eq.refl true))))) (BoundCore.R_of_eq true (s.B (10 ^ 902)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 102)) })) (BoundCore.eq_L_B s (BoundCore.pow_split 10 902 200 4 102 (((10 ^ 200) ^ 4) * (10 ^ 102)) (Eq.refl true) (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 1) } { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 105)) } (Eq.refl true)))) (BoundCore.L_pow s false 2 (depth s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 105)) } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_mul s false (10 ^ 905) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 200) ^ 4) * (10 ^ 105)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq_cert false (BoundCore.pow_split 10 905 200 4 105 (((10 ^ 200) ^ 4) * (10 ^ 105)) (Eq.refl true) (by norm_num)) (BoundCore.R_of_eq false (((10 ^ 200) ^ 4) * (10 ^ 105)) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 200) ^ 4) * (10 ^ 105)) }) (BoundCore.v_lit s (((10 ^ 200) ^ 4) * (10 ^ 105))))) (BoundCore.R_of_eq false s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))))))
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by exact (Nat.le_trans (BoundCore.L_mul s true (1025 ^ (4096 * depth s)) (Q s * 4 + 1) { n := 0, b := 0, t := 1, c := (45056 * (((10 ^ 200) ^ 4) * (10 ^ 105))) } (45056 * (((10 ^ 200) ^ 4) * (10 ^ 105))) ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 2) (by convert (BoundCore.L_pow s true 1025 (4096 * depth s) { n := 0, b := 0, t := 0, c := 11 } { n := 0, b := 0, t := 1, c := (4096 * (((10 ^ 200) ^ 4) * (10 ^ 105))) } (BoundCore.L_lit_hi s 1025 11 (Eq.refl true)) (BoundCore.R_mul s true 4096 (depth s) { n := 0, b := 0, t := 0, c := 4096 } { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 105)) } (BoundCore.R_of_eq true 4096 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4096 }) (BoundCore.v_lit s 4096)) (BoundCore.R_mul s true (10 ^ 905) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 200) ^ 4) * (10 ^ 105)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq_cert true (BoundCore.pow_split 10 905 200 4 105 (((10 ^ 200) ^ 4) * (10 ^ 105)) (Eq.refl true) (by norm_num)) (BoundCore.R_of_eq true (((10 ^ 200) ^ 4) * (10 ^ 105)) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 200) ^ 4) * (10 ^ 105)) }) (BoundCore.v_lit s (((10 ^ 200) ^ 4) * (10 ^ 105))))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s))))) using 3; simp [BoundCore.G.mul, BoundCore.G.coef]) (BoundCore.R_trans true (Q s * 4 + 1) (Nat.pow 2 ((BoundCore.v s { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 1) }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 2) })) (BoundCore.L_add (Q s * 4) 1 (BoundCore.v s { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 1) }) (BoundCore.L_mul s true (Q s) 4 { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 102)) } (((10 ^ 200) ^ 4) * (10 ^ 102)) 1 (BoundCore.R_of_eq true (s.B (10 ^ 902)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 102)) })) (BoundCore.eq_L_B s (BoundCore.pow_split 10 902 200 4 102 (((10 ^ 200) ^ 4) * (10 ^ 102)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true 4 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 })) (BoundCore.L_lit_hi s 4 2 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 0, t := 1, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 1) })) (BoundCore.L_lit_hi s 1 0 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 1) } (Eq.refl true)))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 1) }).add 1) (BoundCore.v s { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 2) }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 1) }) 1 { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 1) } ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 1) 1 (Nat.le_refl (BoundCore.v s { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 1) })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 1, c := 1 } (Eq.refl true)))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := ((45056001 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 2) } { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) } (Eq.refl true)))) (BoundCore.R_of_eq false (s.B (10 ^ 950)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) })) (BoundCore.eq_L_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num))))))
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ _
    exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (base * 32 ^ 34)) (BoundCore.v s { n := 0, b := (1496577676626844588240573268701473812127674924007424 * (10 ^ 24)), t := 0, c := 1 }) (BoundCore.v_B s (1496577676626844588240573268701473812127674924007424 * (10 ^ 24)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (1496577676626844588240573268701473812127674924007424 * (10 ^ 24)), t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 100)) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 100)))))
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (Nat.le_trans (BoundCore.R_trans true (4 * s.mesoNames + 1) (Nat.pow 2 ((BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 2 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 3 })) (BoundCore.L_add (4 * s.mesoNames) 1 (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 2 }) (BoundCore.L_mul s true 4 s.mesoNames { n := 0, b := (10 ^ 20), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 4 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 })) (BoundCore.L_lit_hi s 4 2 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_pow s true 2 (s.B (10 ^ 20)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 2 })) (BoundCore.L_lit_hi s 1 0 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 20), t := 0, c := 2 } (Eq.refl true)))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 2 }).add 1) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 3 }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 2 }) 1 { n := 0, b := (10 ^ 20), t := 0, c := 2 } 2 1 (Nat.le_refl (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 2 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 20), t := 0, c := 3 } { n := 0, b := (10 ^ 24), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B base) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 24), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B base) (BoundCore.v s { n := 0, b := (10 ^ 24), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 24))))))
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (Nat.le_trans (BoundCore.L_mul s true 1024 (Q s) { n := 0, b := 0, t := 1, c := 1 } 1 (((10 ^ 200) ^ 4) * (10 ^ 102)) (BoundCore.R_trans true 1024 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 10 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 })) (BoundCore.L_lit_hi s 1024 10 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 10 } { n := 0, b := 0, t := 1, c := 1 } (Eq.refl true))))) (BoundCore.R_of_eq true (s.B (10 ^ 902)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 102)) })) (BoundCore.eq_L_B s (BoundCore.pow_split 10 902 200 4 102 (((10 ^ 200) ^ 4) * (10 ^ 102)) (Eq.refl true) (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 102))) + 1) } { n := 0, b := (10 ^ 24), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B base) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 24), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B base) (BoundCore.v s { n := 0, b := (10 ^ 24), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 24))))))
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by rw [fuel_low]; exact (Nat.le_trans (BoundCore.R_add s true (4096 * depth s) 1 { n := 0, b := 0, t := 1, c := (4096 * (((10 ^ 200) ^ 4) * (10 ^ 105))) } (4096 * (((10 ^ 200) ^ 4) * (10 ^ 105))) 1 (BoundCore.R_mul s true 4096 (depth s) { n := 0, b := 0, t := 0, c := 4096 } { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 105)) } (BoundCore.R_of_eq true 4096 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4096 }) (BoundCore.v_lit s 4096)) (BoundCore.R_mul s true (10 ^ 905) s.T { n := 0, b := 0, t := 0, c := (((10 ^ 200) ^ 4) * (10 ^ 105)) } { n := 0, b := 0, t := 1, c := 1 } (BoundCore.R_of_eq_cert true (BoundCore.pow_split 10 905 200 4 105 (((10 ^ 200) ^ 4) * (10 ^ 105)) (Eq.refl true) (by norm_num)) (BoundCore.R_of_eq true (((10 ^ 200) ^ 4) * (10 ^ 105)) (BoundCore.v s { n := 0, b := 0, t := 0, c := (((10 ^ 200) ^ 4) * (10 ^ 105)) }) (BoundCore.v_lit s (((10 ^ 200) ^ 4) * (10 ^ 105))))) (BoundCore.R_of_eq true s.T (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.v_T s)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 0, t := 1, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 1, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := ((4096 * (((10 ^ 200) ^ 4) * (10 ^ 105))) + 1) } { n := 0, b := (10 ^ 24), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B base) (BoundCore.v s { n := 0, b := (10 ^ 24), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 24)))))
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩
end Separator.Fast
theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAT.Tensor.Diagonal
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.SocketCharge
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal
open Classical
variable {K X : Type}
def pulse (k : Socket K) : Socket K → ℤ :=
  postAt k 1 + postAt k.swap (-1)
def socketCharge (sock : X → Port → Socket K) (x : X) : Socket K → ℤ :=
  ∑ p, pulse (sock x p)
theorem pulse_swap (k : Socket K) : pulse k.swap = - pulse k := by
  ext a; simp only [pulse, Prod.swap_swap, Pi.add_apply, Pi.neg_apply, postAt_apply]
  split_ifs <;> decide
theorem sum_pulse [DecidableEq K] (s : Multiset (Socket K)) (k : Socket K) :
    (s.map pulse).sum k = (s.count k : ℤ) - s.count k.swap := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih,
      Multiset.count_cons, Multiset.count_cons]
    have h : k = j.swap ↔ k.swap = j := by
      rw [← Prod.swap_injective.eq_iff, Prod.swap_swap]
    simp only [pulse, Pi.add_apply, postAt_apply, h]
    split_ifs <;> omega
theorem sum_socketCharge (sock : X → Port → Socket K) (m : Multiset X) :
    (m.map (socketCharge sock)).sum = ((sockets sock m).map pulse).sum := by
  simp only [socketCharge, sockets, Multiset.map_bind, Multiset.map_tab, Multiset.sum_bind,
    Multiset.sum_tab]
  rfl
theorem socketCharge_le_iff (sock : X → Port → Socket K) (m : Multiset X) :
    (∀ k, (m.map (socketCharge sock)).sum k ≤ 0) ↔ Bal sock m := by
  simp_rw [sum_socketCharge, sum_pulse, sub_nonpos, Int.ofNat_le]
  rw [Bal, inBal_count]
  exact ⟨fun h k => le_antisymm (by simpa using h k.swap) (h k), fun h k => (h k).ge⟩
variable {c : Codec K} {w : ℕ} {S : Signals X} {k : ℕ}
theorem emits_pulse {f : X → Socket K}
    (hf : (c.prod c).Easy w S k f) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (k+k) (fun x => pulse (f x)) :=
  Codec.Emits.add
    (.single hf (.const 1) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)
    (.single (hf.snd.prod hf.fst) (.const (-1)) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)
theorem emits_socketCharge {sock : X → Port → Socket K}
    (hs : ∀ p, (c.prod c).Easy w S k (fun x => sock x p)) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (4*(k+k)) (socketCharge sock) := by
  simpa only [Fintype.card_fin] using! Codec.Emits.sum (fun p => emits_pulse (hs p) hk)
theorem sum_filter_post {Y M : Type*} [AddCommMonoid M] (m : Multiset Y)
    (p : Y → Prop) [DecidablePred p] (f : Y → M) :
    ((m.filter p).map f).sum = (m.map (fun y => if p y then f y else 0)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    by_cases h : p y <;> simp [h, ih]
private theorem sum_zero_of_flip {D A : Type} [Fintype D]
    (f : D → A → ℤ) {g : D → D} (hg : Function.Involutive g)
    (h : ∀ d, f (g d) = - f d) :
    ∑ d, f d = 0 := by
  have he : -(∑ d, f d) = ∑ d, f d := by
    simp_rw [← Finset.sum_neg_distrib, ← h]
    exact Equiv.sum_comp (Function.Involutive.toPerm g hg) f
  ext a
  have := congrFun he a
  rw [Pi.neg_apply] at this
  rw [Pi.zero_apply]
  omega
variable {V Y : Type} [Finite K] [Finite V] {G : Map V}
theorem load_pulse (a : Socket K) : load (pulse a) ≤ 2 :=
  (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))
theorem socketCharge_sparse [Fintype Y] {sock : X → Port → Socket K}
    {f : V → X} (key : X → Y) (h : G.Match (onPorts sock f)) :
    (∑ y, load ((((Multiset.tab f).filter (fun x => key x = y)).map
      (socketCharge sock)).sum)) ≤
      Nat.card {d : Dart V // key (f d.1) ≠ key (f (G.flip d).1)} * 2 := by
  let := Fintype.ofFinite V
  let q (d : Dart V) := key (f d.1)
  let m (d : Dart V) := pulse (onPorts sock f d)
  have hm (d : Dart V) : m (G.flip d) = -m d := by
    unfold m; rw [h d, pulse_swap]
  let tail (d : Dart V) := if q d ≠ q (G.flip d) then m d else 0
  have cyc (y : Y) :
      ((((Multiset.tab f).filter (fun x => key x = y)).map
        (socketCharge sock)).sum) = ∑ d, if q d = y then tail d else 0 := by
    calc
      _ = ∑ d, if q d = y then m d else 0 := by
        rw [sum_filter_post, Multiset.map_tab, Multiset.sum_tab, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro v _
        by_cases hv : key (f v) = y <;> simp [q, hv]
        rfl
      _ = _ := by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        apply sum_zero_of_flip _ G.involutive
        intro d
        by_cases e : q d = q (G.flip d)
        · by_cases a : q (G.flip d) = y <;> simp [tail, e, a, hm]
        · simp [tail, e, Ne.symm e]
  simp_rw [cyc]
  refine (Finset.sum_le_sum (fun _ _ => load_finset_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d, if q d ≠ q (G.flip d) then 2 else 0 := by
      apply Finset.sum_le_sum
      intro d _
      rw [Finset.sum_eq_single_of_mem (q d) (Finset.mem_univ _)]
      · rw [ite_eq_left rfl]
        unfold tail
        split
        · exact load_pulse _
        · exact load_zero.le
      · intro y _ hy
        rw [ite_eq_right (Ne.symm hy), load_zero]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
end OAT.Tensor.Diagonal
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.SocketCharge

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoom
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
open Classical
abbrev Scale.loomCap (s : Scale) := s.N * s.B (peak + 10^20)
structure Loom (s : Scale) where
  R : Type
  [finite : Finite R]
  test : Env R → Prop
  mark : R → Bool
  label : R → s.pid × Bool
  D : Type
  [finiteD : Finite D]
  charge : R → D → ℤ
  exp : R → ℤ
  weight : R → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
namespace Loom
noncomputable instance _inst_loom_fin {s : Scale} (L : Loom s) : Finite L.R := L.finite
noncomputable instance _inst_loom_finD {s : Scale} (L : Loom s) : Finite L.D := L.finiteD
variable {s : Scale} (L : Loom s) {V : Type}
def Woven (G : Map V) (f : V → L.R) : Prop :=
  ∀ v, L.test (G.env f v)
def Weavable (m : Multiset L.R) : Prop :=
  ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
    Multiset.tab f = m ∧ L.Woven G f
def Inputs (x : s.Input) (m : Multiset L.R) : Prop :=
  ((m.filter fun r => L.mark r).map L.label) = Multiset.tab fun p => (p, x p)
structure Checks (x : s.Input) (m : Multiset L.R) : Prop where
  inputs : L.Inputs x m
  charges : ∀ d, (m.map L.charge).sum d ≤ 0
  size : m.card ≤ s.loomCap
  lo : -(s.D : ℤ) ≤ (m.map L.exp).sum
  hi : (m.map L.exp).sum ≤ 0
structure Valid (x : s.Input) (m : Multiset L.R) : Prop extends L.Checks x m where
  weavable : L.Weavable m
abbrev Config (x : s.Input) := {m // L.Valid x m}
instance (x : s.Input) : Finite (L.Config x) :=
  Multiset.finite_of_cardBound s.loomCap (fun _ h => h.size)
def term (m : Multiset L.R) : ℝ :=
  cash (m.map L.exp).sum * (m.map L.weight).prod
def val (x : s.Input) : ℝ := ∑ᶠ m : L.Config x, L.term m.val
structure Neat (G : Map V) (f : V → L.R) : Prop where
  woven : L.Woven G f
  inj : Function.Injective f
  unique : ∀ H, L.Woven H f → H = G
  preconn : G.Preconn
  sparse : G.Sparse (s.N * s.L)
def Regular : Prop :=
  ∀ x m, L.Valid x m →
    ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
      Multiset.tab f = m ∧ L.Neat G f
structure CutParams where
  sep : MesoScheme s
  name : L.R ↪ Fin s.mesoNames
namespace CutParams
variable {L} (P : CutParams L)
abbrev Alphabet := P.sep.alphabet
abbrev Color := L.R × P.Alphabet
def good (e : Env P.Color) : Prop :=
  L.test (e.map Prod.fst) ∧
    P.sep.test (e.map fun a => (P.name a.1, a.2))
abbrev Row := {e : Env P.Color // P.good e}
def base (r : P.Row) : L.R := r.val.self.1
def key (r : P.Row) : Fin s.mesoNames :=
  P.sep.key r.val.self.2
def sock (r : P.Row) := r.val.sock
end CutParams
abbrev Receipt (s : Scale) := Bool × (s.pid × Bool)
def ticket (j : ℤ) (a : s.pid × Bool) : Receipt s → ℤ :=
  postAt (true,a) j + postAt (false,a) (-j)
def money (r : L.R) : Receipt s → ℤ :=
  ticket (if L.mark r then 1 else 0) (L.label r)
namespace CutParams
variable {L} (P : CutParams L)
abbrev soup : Soup s where
  Row := P.Row
  Coord := Receipt s ⊕ (L.D ⊕ Socket (Dart P.Color))
  Key := Fin s.mesoNames
  charge r := Sum.elim (L.money (P.base r)) (Sum.elim (L.charge (P.base r)) (socketCharge P.sock r))
  extCharge p b := Sum.elim (ticket (-1) (p,b)) 0
  threshold _ := false
  exp := L.exp ∘ P.base
  weight := L.weight ∘ P.base
  weight_bound _ := L.weight_bound _
  cap := s.loomCap
  key := P.key
end CutParams
theorem sum_money (m : Multiset L.R) :
    (m.map L.money).sum = ((((m.filter fun r => L.mark r).map L.label).map (ticket 1)).sum) := by
  rw [Multiset.map_map, sum_filter_post]
  congr 2
  funext r
  simp only [money, Function.comp_apply]
  split
  · rfl
  · simp [ticket]
theorem sum_ticket (m : Multiset (s.pid × Bool)) (j : ℤ) (b : Bool) (a : s.pid × Bool) :
    (m.map (ticket j)).sum (b,a) = (m.count a : ℤ) * (if b then j else -j) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]
theorem money_le_iff (x : s.Input) (m : Multiset L.R) :
    (∀ r, (m.map L.money).sum r + ∑ p, ticket (-1) (p,x p) r ≤ 0) ↔ L.Inputs x m := by
  have ext (r : Receipt s) :
      ∑ p, ticket (-1) (p,x p) r =
        ((Multiset.tab fun p => (p,x p)).map (ticket (-1))).sum r := by
    rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  simp only [sum_money, ext, Receipt, Prod.forall, sum_ticket, Inputs]
  constructor
  · intro h
    exact Multiset.ext.mpr fun a => by
      have h₁ := h true a.1 a.2
      have h₂ := h false a.1 a.2
      simp at h₁ h₂
      omega
  · rintro h (_|_) a <;> rw [h] <;> simp
namespace CutParams
variable {L} (P : CutParams L)
theorem soup_charges (m : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim ((m.map P.base).map L.money).sum
        (Sum.elim ((m.map P.base).map L.charge).sum (m.map (socketCharge P.sock)).sum) := by
  rw [Soup.charges, Multiset.map_map, Multiset.map_map]
  induction m using Multiset.induction_on with
  | empty => funext c; rcases c with _ | _ | _ <;> rfl
  | cons r m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    funext c; rcases c with _ | _ | _ <;> rfl
theorem soup_exponent (m : Multiset P.Row) :
    P.soup.exponent m = ((m.map P.base).map L.exp).sum := by
  rw [Multiset.map_map]
  rfl
theorem soup_term (m : Multiset P.Row) :
    P.soup.term m = L.term (m.map P.base) := by
  rw [term, Multiset.map_map, Multiset.map_map]
  rfl
theorem soup_valid_iff (x : s.Input) (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x (m.map P.base) ∧ Bal P.sock m := by
  have c :
      (∀ a, P.soup.charges m a + ∑ p, P.soup.extCharge p (x p) a ≤
        (P.soup.threshold a).toNat) ↔
      L.Inputs x (m.map P.base) ∧
        (∀ d, ((m.map P.base).map L.charge).sum d ≤ 0) ∧ Bal P.sock m := by
    rw [P.soup_charges]
    simp only [soup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
      Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, money_le_iff,
      socketCharge_le_iff]
  constructor
  · rintro ⟨size, lo, hi, charge⟩
    rw [P.soup_exponent] at lo hi
    obtain ⟨i,u,b⟩ := c.mp charge
    exact ⟨⟨i, u, by rw [Multiset.card_map]; exact size, lo, hi⟩, b⟩
  · rintro ⟨⟨i,u,size,lo,hi⟩,b⟩
    rw [Multiset.card_map] at size
    rw [← P.soup_exponent] at lo hi
    exact ⟨size, lo, hi, c.mpr ⟨i,u,b⟩⟩
def label (r : P.Row) : P.Alphabet := r.val.self.2
def Certified (G : Map V) (f : V → L.R) (c : V → P.Alphabet) : Prop :=
  ∀ v, P.sep.test (G.env (fun u => (P.name (f u), c u)) v)
variable {P} {r : V → P.Row} {G : Map V} {f : V → L.R}
theorem of_match (hg : G.Match (onPorts P.sock r))
    (hf : ∀ v, P.base (r v) = f v) :
    (∀ v, (r v).val = G.env (fun u => (f u, P.label (r u))) v) ∧
      L.Woven G f ∧ P.Certified G f (P.label ∘ r) := by
  have he (v : V) : (r v).val = G.env (fun u => (f u, P.label (r u))) v := by
    simpa only [← hf] using! (Map.match_env (e := fun u => (r u).val)).mp hg v
  have hb (v : V) : P.good (G.env (fun u => (f u, P.label (r u))) v) := by
    rw [← he]
    exact (r v).property
  exact ⟨he, fun v => (hb v).1, fun v => (hb v).2⟩
variable {x : s.Input}
theorem flatten_valid {m : Multiset P.Row} (h : P.soup.Valid x m) :
    L.Valid x (m.map P.base) := by
  obtain ⟨W,_,g,rfl⟩ := Multiset.exists_tab m
  obtain ⟨checks,bal⟩ := (P.soup_valid_iff ..).mp h
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  exact ⟨checks, W, _, _, H, (Multiset.map_tab ..).symm, (of_match hH (fun _ => rfl)).2.1⟩
def flatten (P : CutParams L) (m : P.soup.Config x) : L.Config x :=
  ⟨m.val.map P.base, flatten_valid m.property⟩
theorem lift_neat (P : CutParams L) [Finite V]
    (h : L.Neat G f) (hchecks : L.Checks x (Multiset.tab f)) :
    ∃ r : V → P.Row,
      ((Multiset.tab r).map P.base = Multiset.tab f) ∧
      P.soup.Valid x (Multiset.tab r) ∧ G.Match (onPorts P.sock r) ∧
      Cut G (P.name ∘ f) (P.key ∘ r) s.mesoShrink s.mesoSize ∧
      ∀ m, P.soup.Valid x m → m.map P.base = Multiset.tab f → m = Multiset.tab r := by
  have hn : Function.Injective (P.name ∘ f) := P.name.injective.comp h.inj
  obtain ⟨c,hc,huniq⟩ := P.sep.valid G _ hn
  let r (v : V) : P.Row :=
    ⟨G.env (fun u => (f u, c u)) v, h.woven v, hc v⟩
  have hr : G.Match (onPorts P.sock r) := Map.match_env_of G (fun u => (f u, c u))
  have hb : (Multiset.tab r).map P.base = Multiset.tab f := Multiset.map_tab ..
  refine ⟨r, hb, ?_, hr, P.sep.cut G _ hn c hc, ?_⟩
  · rw [P.soup_valid_iff, hb]
    exact ⟨hchecks, bal_tab.mpr ⟨G, hr⟩⟩
  intro m hm hm'
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq hm'
  obtain ⟨H,hH⟩ := bal_tab.mp ((P.soup_valid_iff ..).mp hm).2
  obtain ⟨he, hw, hc'⟩ := of_match hH hg
  have := h.unique H hw
  subst H
  have hgc (v : V) : P.label (g v) = c v := congrFun (huniq _ hc') v
  congr 1
  funext v
  exact Subtype.ext (by simp only [he, hgc]; rfl)
variable (P)
theorem bijective_flatten (hL : L.Regular) (x : s.Input) :
    Function.Bijective (P.flatten (x := x)) := by
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨m,hm⟩
  obtain ⟨W,_,g,H,rfl,h⟩ := hL _ _ hm
  obtain ⟨r,hb,hv,_,_,hu⟩ := P.lift_neat h hm.toChecks
  exact ⟨⟨_,hv⟩, Subtype.ext hb, fun m' hm' =>
    Subtype.ext (hu _ m'.property (congrArg Subtype.val hm'))⟩
theorem soup_val (hL : L.Regular) (x : s.Input) :
    P.soup.val x = L.val x := by
  simp only [Soup.val, val, P.soup_term]
  exact finsum_comp_equiv (Equiv.ofBijective _ (P.bijective_flatten hL x))
    (f := fun m => L.term m.val)
end CutParams
theorem sum_key_load_le {Y K C : Type} [Finite C] [Fintype K] (m : Multiset Y)
    (key : Y → K) (q : Y → C → ℤ) :
    (∑ k, load (((m.filter fun y => key y = k).map q).sum)) ≤ (m.map (load ∘ q)).sum := by
  refine (Finset.sum_le_sum (fun k _ => load_multiset_sum_le ..)).trans ?_
  simp_rw [sum_filter_post]
  rw [← Multiset.sum_map_sum]
  simp
theorem money_sparse {x : s.Input} {m : Multiset L.R} (hm : L.Inputs x m) :
    (m.map (load ∘ L.money)).sum ≤ s.N * 2 := by
  calc
    _ ≤ (m.map (fun r => if L.mark r then 2 else 0)).sum := by
      apply Multiset.sum_map_le_sum_map
      intro r _
      rw [Function.comp_apply, money]
      split
      · exact (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))
      · simp [ticket, load_zero]
    _ = (m.filter fun r => L.mark r).card * 2 := by
      rw [← sum_filter_post]
      simp
    _ = _ := by
      rw [← Multiset.card_map L.label, hm, Multiset.card_tab]
      simp [Scale.pid, Scale.N]
namespace CutParams
variable {L} (P : CutParams L) [Finite V] {x : s.Input}
theorem sparsity_le {G : Map V} {r : V → P.Row}
    (hg : G.Match (onPorts P.sock r)) (hconn : G.Preconn)
    (hv : P.soup.Valid x (Multiset.tab r)) :
    P.soup.sparsity (Multiset.tab r) ≤
      (G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D) +
        (s.N * 2 + G.cross (P.key ∘ r) * 2) := by
  let m := Multiset.tab r
  let g := P.soup.group m
  let q := P.key ∘ r
  let money k := load (((g k).map (L.money ∘ P.base)).sum)
  let socket k := load (((g k).map (socketCharge P.sock)).sum)
  let active (k : P.soup.Key) := if k ∈ Set.range q then 1 + Nat.card L.D else 0
  have hmoney : ∑ k, money k ≤ s.N * 2 := by
    have h := L.money_sparse (flatten_valid hv).inputs
    rw [Multiset.map_map] at h
    exact (sum_key_load_le m P.key (L.money ∘ P.base)).trans h
  have hsocket : ∑ k, socket k ≤ _ := socketCharge_sparse P.key hg
  have hactive : ∑ k, active k ≤ (G.cross q + 1) * (1 + Nat.card L.D) := by
    calc
      _ = Nat.card (Set.range q) * (1 + Nat.card L.D) := by
        unfold active
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        change _ = Nat.card {k // k ∈ Set.range q}
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ _ := Nat.mul_le_mul_right _ (G.card_range_le_cross_add_one hconn _)
  refine le_trans ?_ (Nat.add_le_add hactive (Nat.add_le_add hmoney hsocket))
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  change @ite _ (g k = 0) ?_ 0 1 + load (P.soup.charges (g k)) ≤ _
  split
  next h =>
    rw [h]
    simp [Soup.charges, load_zero]
  next h =>
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero h
    unfold g Soup.group at hz
    simp only [Multiset.mem_filter] at hz
    obtain ⟨hz,hk⟩ := hz
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hz
    have he : active k = 1 + Nat.card L.D := ite_eq_left ⟨v,hk⟩
    rw [he, P.soup_charges, load_sum_elim, load_sum_elim, Multiset.map_map]
    change 1 + (money k + (?_ + socket k)) ≤ _
    calc
      _ ≤ 1 + (money k + (Nat.card L.D + socket k)) :=
        Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add (load_le_card _) le_rfl))
      _ = _ := by ac_rfl
theorem sparse_result (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1)
    {m : Multiset P.Row} (hv : P.soup.Valid x m) :
    P.soup.sparsity m ≤ s.N * s.B (peak-gap) ∧
    ∀ k, (P.soup.group m k).card ≤ s.mesoSize := by
  have raw := flatten_valid hv
  obtain ⟨W, _, f, G, he, h⟩ := hL _ _ raw
  rw [← he] at raw
  obtain ⟨r, _, _, hg, cut, hu⟩ := P.lift_neat h raw.toChecks
  have := hu m hv he.symm
  subst m
  constructor
  · have hsize : Nat.card W ≤ s.loomCap := (Multiset.card_tab f ▸ raw.size)
    have hc : G.cross (P.key ∘ r) ≤ s.N * s.B (peak - 3*gap/2) := by
      apply (Nat.mul_le_mul_left_iff (show 0 < s.mesoShrink from s.B_pos _)).mp
      refine (cut.bound _ h.sparse).trans ?_
      exact (Nat.le_trans (BoundCore.R_add s true (Nat.card W) (s.mesoSize * (s.N * s.L)) { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (Nat.card W) s.loomCap (BoundCore.v s { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)), t := 0, c := 1 }) hsize (BoundCore.R_mul s true s.N (s.B (peak + 10 ^ 20)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B (peak + 10 ^ 20)) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_add (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)) BoundCore.peak_eq' (Eq.refl (10 ^ 20)) (by norm_num)))))) (BoundCore.R_trans true (s.mesoSize * (s.N * s.L)) (BoundCore.v s { n := 1, b := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 150))) + 1000000), t := 0, c := 1 }) (BoundCore.v s { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_mul s true s.mesoSize (s.N * s.L) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 } { n := 1, b := 1000000, t := 0, c := 1 } (BoundCore.R_of_eq true (s.B (10 ^ 950)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num)))) (BoundCore.R_mul s true s.N s.L { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := ((1 * (((10 ^ 200) ^ 4) * (10 ^ 150))) + 1000000), t := 0, c := 1 } { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)), t := 0, c := 2 } { n := 1, b := (((1 * (10 ^ 101)) + 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_mul s false s.mesoShrink (s.N * s.B (peak - 3 * gap / 2)) { n := 0, b := (2 * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 } { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (BoundCore.R_of_eq false (s.B (2 * gap)) (BoundCore.v s { n := 0, b := (2 * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_mul (2 * (((10 ^ 200) ^ 4) * (10 ^ 100))) (Eq.refl 2) BoundCore.gap_eq' (by norm_num)))) (BoundCore.R_mul s false s.N (s.B (peak - 3 * gap / 2)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B (peak - 3 * gap / 2)) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.peak_eq' (BoundCore.eq_div (15 * (((10 ^ 200) ^ 4) * (10 ^ 99))) (BoundCore.eq_mul (3 * (((10 ^ 200) ^ 4) * (10 ^ 100))) (Eq.refl 3) BoundCore.gap_eq' (by norm_num)) (Eq.refl 2) (by norm_num)) (by norm_num))))))))
    refine (P.sparsity_le hg h.preconn hv).trans ?_
    exact (Nat.le_trans (BoundCore.R_add s true ((G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D)) (s.N * 2 + G.cross (P.key ∘ r) * 2) { n := 1, b := (((10 ^ 200) ^ 5) - ((15 * (((10 ^ 200) ^ 4) * (10 ^ 99))) - 1)), t := 0, c := 4 } 4 1 (BoundCore.R_mul s true (G.cross (P.key ∘ r) + 1) (1 + Nat.card L.D) { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 2 } { n := 0, b := 1, t := 0, c := 2 } (BoundCore.R_add s true (G.cross (P.key ∘ r)) 1 { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (G.cross (P.key ∘ r)) (s.N * s.B (peak - 3 * gap / 2)) (BoundCore.v s { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) hc (BoundCore.R_mul s true s.N (s.B (peak - 3 * gap / 2)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B (peak - 3 * gap / 2)) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.peak_eq' (BoundCore.eq_div (15 * (((10 ^ 200) ^ 4) * (10 ^ 99))) (BoundCore.eq_mul (3 * (((10 ^ 200) ^ 4) * (10 ^ 100))) (Eq.refl 3) BoundCore.gap_eq' (by norm_num)) (Eq.refl 2) (by norm_num)) (by norm_num)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true 1 (Nat.card L.D) { n := 0, b := 1, t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_trans true (Nat.card L.D) (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) hd (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))))) (BoundCore.R_trans true (s.N * 2 + G.cross (P.key ∘ r) * 2) (BoundCore.v s { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 3 }) (BoundCore.v s { n := 1, b := (((10 ^ 200) ^ 5) - ((15 * (((10 ^ 200) ^ 4) * (10 ^ 99))) - 1)), t := 0, c := 1 }) (BoundCore.R_add s true (s.N * 2) (G.cross (P.key ∘ r) * 2) { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (s.N * 2) (BoundCore.v s { n := 1, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.R_mul s true s.N 2 { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := 0, t := 0, c := 2 } { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (G.cross (P.key ∘ r)) 2 { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_trans true (G.cross (P.key ∘ r)) (s.N * s.B (peak - 3 * gap / 2)) (BoundCore.v s { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) hc (BoundCore.R_mul s true s.N (s.B (peak - 3 * gap / 2)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B (peak - 3 * gap / 2)) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.peak_eq' (BoundCore.eq_div (15 * (((10 ^ 200) ^ 4) * (10 ^ 99))) (BoundCore.eq_mul (3 * (((10 ^ 200) ^ 4) * (10 ^ 100))) (Eq.refl 3) BoundCore.gap_eq' (by norm_num)) (Eq.refl 2) (by norm_num)) (by norm_num)))))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := (((10 ^ 101) - 15) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 3 } { n := 1, b := (((10 ^ 200) ^ 5) - ((15 * (((10 ^ 200) ^ 4) * (10 ^ 99))) - 1)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := (((10 ^ 200) ^ 5) - ((15 * (((10 ^ 200) ^ 4) * (10 ^ 99))) - 1)), t := 0, c := 5 } { n := 1, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_mul s false s.N (s.B (peak - gap)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B (peak - gap)) (BoundCore.v s { n := 0, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))) BoundCore.peak_eq' BoundCore.gap_eq' (by norm_num)))))))
  · intro k
    simp only [Soup.group, Multiset.filter_tab, Multiset.card_tab]
    exact cut.small k
theorem smallA (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1) : P.soup.SmallA where
  cap := le_rfl
  sparse _ _ h := (P.sparse_result hL hd h).1
  group _ _ h := (P.sparse_result hL hd h).2
end CutParams
end Loom
end OAT.Tensor.Diagonal
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoom

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseABus
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
open Classical
namespace Scale
variable (s : Scale)
abbrev headerLen := s.headerCodec.len
abbrev arity := s.headerLen + s.L*s.n
def headerBit (h : s.Header) (i : Fin s.headerLen) : Bool :=
  s.headerCodec.val h ((Finite.equivFin _).symm i)
def early (i : Fin s.headerLen) : Fin s.arity :=
  Fin.castAdd _ i
abbrev cable (i : Fin s.L) (j : Fin s.n) : Fin s.arity :=
  s.cableTerm s.headerLen i j
def ask (u : s.Invoc) : Fin s.arity → Bool :=
  Fin.addCases (s.headerBit u.1)
    (fun t => u.2 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
@[simp] theorem ask_early (u : s.Invoc) (i : Fin s.headerLen) :
    s.ask u (s.early i) = s.headerBit u.1 i := by
  simp [ask, early]
@[simp] theorem ask_cable (u : s.Invoc) (i : Fin s.L) (j : Fin s.n) :
    s.ask u (s.cable i j) = u.2 i j := by
  rw [ask, cable, cableTerm, Fin.addCases_right, Equiv.symm_apply_apply]
theorem terminal_cases (t : Fin s.arity) :
    (∃ a, t = s.early a) ∨ ∃ i j, t = s.cable i j := by
  refine Fin.addCases (fun a => .inl ⟨a,rfl⟩) (fun b => .inr ?_) t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨i,j,rfl⟩
theorem ask_inj : Function.Injective s.ask := by
  intro x y h
  apply Prod.ext
  · apply s.headerCodec.inj
    funext i
    obtain ⟨a,rfl⟩ := (Finite.equivFin _).symm.surjective i
    exact (s.ask_early x a).symm.trans ((congrFun h (s.early a)).trans (s.ask_early y a))
  · funext i j
    simpa using congrFun h (s.cable i j)
abbrev Call := s.Pin × s.Wiring
def header (x : s.Input) (c : s.Call) (p : s.pid) : s.Header :=
  (p, x p, c.1)
def invoke (x : s.Input) (c : s.Call) (p : s.pid) : s.Invoc :=
  (s.header x c p, c.2.val p)
def query (x : s.Input) (c : s.Call) (p : s.pid) : Fin s.arity → Bool :=
  s.ask (s.invoke x c p)
def origin : s.pid := fun _ => false
theorem query_inj (x : s.Input) : Function.Injective (s.query x) := by
  intro c d h
  have h' (p : s.pid) : s.invoke x c p = s.invoke x d p := s.ask_inj (congrFun h p)
  apply Prod.ext
  · exact congrArg (fun u => u.1.2.2) (h' s.origin)
  · exact Subtype.ext (funext fun p => congrArg Prod.snd (h' p))
def shift (i : s.Pin) : ℤ := -(i.val : ℤ)
theorem shift_nonpos (i : s.Pin) : s.shift i ≤ 0 := by simp [shift]
end Scale
structure Bus (s : Scale) where
  D : Type
  [finite : Finite D]
  kit : Kit s.arity D
  gate : CostGate D
namespace Bus
noncomputable instance _inst_bus_fin {s : Scale} (B : Bus s) : Finite B.D := B.finite
variable {s : Scale} (B : Bus s)
abbrev Record := s.Header × B.kit.R
def root : Fin s.arity := ⟨0,B.kit.pos⟩
def marked (t : B.kit.R) : Bool :=
  decide (B.kit.terminal t = some B.root)
theorem marked_iff (t : B.kit.R) : B.marked t = true ↔ B.kit.terminal t = some B.root :=
  decide_eq_true_iff
def bonus {α : Type} [Zero α] (f : s.Pin → α) (r : B.Record) : α :=
  if B.marked r.2 ∧ r.1.1 = s.origin then f r.1.2.2 else 0
def offset (i : s.Pin) (d : B.D) :=
  B.gate.slope d * s.shift i - B.gate.limit d
def Preamble (r : B.Record) : Prop :=
  ∀ a, B.kit.terminal r.2 = some (s.early a) → B.kit.bit r.2 = s.headerBit r.1 a
def Slot (d : Dart B.kit.R) (i : Fin s.L) (j : Fin s.n) : Prop :=
  B.kit.terminal d.1 = some (s.cable i j) ∧ d.2 = 0
def Fits (d d' : Dart B.kit.R) : Prop :=
  B.kit.sock d'.1 d'.2 = (B.kit.sock d.1 d.2).swap
def Internal (d d' : Dart B.kit.R) : Prop :=
  (¬∃ i j, B.Slot d i j) ∧ B.Fits d d'
def Bridge (d d' : Dart B.kit.R) (i : Fin s.L) : Prop :=
  (∃ j, B.Slot d i j ∧ B.Slot d' i j.rev) ∧
    B.kit.bit d.1 = B.kit.bit d'.1 ∧ B.Fits d d
abbrev forget (d : Dart B.Record) : Dart B.kit.R := (d.1.2, d.2)
def Linked (d d' : Dart B.Record) : Prop :=
  (B.Internal (B.forget d) (B.forget d') ∧ d'.1.1 = d.1.1) ∨
    ∃ i, B.Bridge (B.forget d) (B.forget d') i ∧
      d'.1.1.1 = s.neighbor d.1.1.1 i ∧
      d'.1.1.2.2 = d.1.1.2.2
abbrev loom : Loom s where
  R := B.Record
  test e := B.Preamble e.self ∧ ∀ u, B.Linked (e.self,u) (e.nbr u)
  mark r := B.marked r.2
  label r := (r.1.1, r.1.2.1)
  D := B.D
  charge r := B.kit.charge r.2 + B.bonus B.offset r
  exp r := B.bonus s.shift r + B.kit.charge r.2 B.gate.τ
  weight r := B.kit.wt r.2
  weight_bound _ := B.kit.cheap _
abbrev Deal (x : s.Input) :=
  Σ c : s.Call, ∀ p, B.kit.Cfg (s.query x c p)
variable {x : s.Input}
def records (t : B.Deal x) : Multiset B.Record :=
  ∑ p, (t.2 p).rows.map (Prod.mk (s.header x t.1 p))
def cost (t : B.Deal x) :=
  ∑ p, B.kit.cost (t.2 p).rows
def Accepted (t : B.Deal x) : Prop :=
  B.gate.Accept (s.shift t.1.1) (B.cost t)
def exponent (t : B.Deal x) :=
  B.gate.exponent (s.shift t.1.1) (B.cost t)
def Bounded : Prop :=
  ∀ x (t : B.Deal x), B.Accepted t →
    (∑ p, (t.2 p).rows.card) ≤ s.loomCap ∧
    -(s.D : ℤ) ≤ B.exponent t ∧ B.exponent t ≤ 0
private theorem mmap_sum {I A C : Type} (S : Finset I) (m : I → Multiset A) (f : A → C) :
    (∑ i ∈ S, m i).map f = ∑ i ∈ S, (m i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _
private theorem filter_sum {I A : Type} (S : Finset I) (m : I → Multiset A)
    (p : A → Prop) [DecidablePred p] :
    (∑ i ∈ S, m i).filter p = ∑ i ∈ S, (m i).filter p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.filter_add, ih]
theorem records_rows (t : B.Deal x) (p : s.pid) :
    ((B.records t).filter fun r => r.1.1 = p).map Prod.snd = (t.2 p).rows := by
  rw [records, filter_sum, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · rw [Multiset.filter_map, Multiset.map_map]
    simp [Function.comp_def, Scale.header]
  · intro q _ h
    rw [Multiset.filter_map]
    simp [Function.comp_def, Scale.header, h]
theorem records_inj (x : s.Input) : Function.Injective (B.records (x := x)) := by
  intro t t' h
  have he (p) : (t.2 p).rows = (t'.2 p).rows := by
    rw [← B.records_rows, ← B.records_rows, h]
  have hcall : t.1 = t'.1 := by
    apply s.query_inj x
    funext p
    have h₁ := (t.2 p).valid
    have h₂ := (t'.2 p).valid
    rw [← he] at h₂
    have hne : (t.2 p).rows ≠ 0 := by
      intro h0
      simpa [h0, Knit.roots] using h₁.roots
    exact (Knit.existsUnique_valid h₁.bal h₁.roots.le hne).unique h₁ h₂
  rcases t with ⟨c,u⟩
  rcases t' with ⟨c',u'⟩
  change c = c' at hcall
  subst c'
  exact congrArg (Sigma.mk c) (funext fun p => Knit.Cfg.ext _ (he p))
theorem card_marked (m : Multiset B.kit.R) :
    (m.filter fun t => B.marked t).card = B.kit.roots m := by
  rw [Knit.roots, Multiset.count_map]
  exact congrArg _ (Multiset.filter_congr (fun t _ => (B.marked_iff t).trans eq_comm))
theorem marks (t : B.Deal x) {A : Type} (f : s.Header → A) :
    ((B.records t).filter fun r => B.marked r.2).map (fun r => f r.1) =
      Multiset.tab fun p => f (s.header x t.1 p) := by
  rw [records, filter_sum, mmap_sum, Multiset.tab_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Multiset.filter_map, Multiset.map_map]
  change (((t.2 p).rows.filter fun r => B.marked r).map (fun _ => f (s.header x t.1 p))) = _
  simp [B.card_marked, (t.2 p).valid.roots]
theorem sum_bonus (t : B.Deal x) {A : Type} [AddCommMonoid A] (f : s.Pin → A) :
    ((B.records t).map (B.bonus f)).sum = f t.1.1 := by
  let g (h : s.Header) := if h.1 = s.origin then f h.2.2 else 0
  have : B.bonus f = (fun r => if B.marked r.2 then g r.1 else 0) := by
    funext r
    simp [bonus, g, ite_and]
  rw [this, ← sum_filter_post, B.marks, Multiset.sum_tab]
  simp [g, Scale.header]
theorem inputs (t : B.Deal x) : B.loom.Inputs x (B.records t) :=
  B.marks t (fun h => (h.1,h.2.1))
theorem sum_cost (t : B.Deal x) :
    ((B.records t).map (fun r => B.kit.charge r.2)).sum = B.cost t := by
  simp only [records, mmap_sum, Multiset.sum_sum, Multiset.map_map]
  rfl
theorem sum_exp (t : B.Deal x) :
    ((B.records t).map B.loom.exp).sum = B.exponent t := by
  simp only [loom]
  rw [Multiset.sum_map_add, B.sum_bonus, exponent, CostGate.exponent, ← B.sum_cost,
    Pi.multiset_sum_apply, Multiset.map_map]
  rfl
theorem accepted_iff (t : B.Deal x) :
    B.Accepted t ↔ ∀ d, ((B.records t).map B.loom.charge).sum d ≤ 0 := by
  simp only [Accepted, CostGate.Accept, loom]
  rw [Multiset.sum_map_add, B.sum_bonus, B.sum_cost]
  simp only [Pi.add_apply, offset, ← add_sub_assoc, sub_nonpos]
theorem checks_iff (hb : B.Bounded) (t : B.Deal x) :
    B.loom.Checks x (B.records t) ↔ B.Accepted t := by
  refine ⟨fun h => (B.accepted_iff _).mpr h.charges, fun h => ?_⟩
  obtain ⟨size,lo,hi⟩ := hb _ _ h
  rw [← B.sum_exp] at lo hi
  exact ⟨B.inputs t, (B.accepted_iff _).mp h, by simpa [records, Multiset.card_sum], lo, hi⟩
structure Correct : Prop where
  neat (x : s.Input) (t : B.Deal x) :
    ∃ (V : Type) (_ : Finite V) (f : V → B.Record) (G : Map V),
      Multiset.tab f = B.records t ∧ B.loom.Neat G f
  extract (x : s.Input) (m : Multiset B.Record) :
    B.loom.Valid x m → ∃ t : B.Deal x, B.records t = m
theorem regular (h : B.Correct) : B.loom.Regular := by
  intro x m hm
  obtain ⟨t,rfl⟩ := h.extract _ _ hm
  exact h.neat x t
theorem valid_iff (hb : B.Bounded) (h : B.Correct) (t : B.Deal x) :
    B.loom.Valid x (B.records t) ↔ B.Accepted t := by
  rw [← B.checks_iff hb]
  obtain ⟨V,_,f,G,hf,hg⟩ := h.neat x t
  exact ⟨Loom.Valid.toChecks, fun hc => ⟨hc, V, _, f, G, hf, hg.woven⟩⟩
theorem records_term (t : B.Deal x) :
    B.loom.term (B.records t) = cash (B.exponent t) *
      ((∏ p, B.kit.weight (t.2 p).rows : ℤ) : ℝ) := by
  rw [Loom.term, B.sum_exp, records, mmap_sum]
  simp only [Multiset.prod_sum, Multiset.map_map]
  rfl
theorem loom_val (hb : B.Bounded) (h : B.Correct) (x : s.Input) :
    B.loom.val x = ∑ c : s.Call,
      bundleValue (fun _ => B.kit) B.gate (s.query x c) (s.shift c.1) := by
  let g (t : {t : B.Deal x // B.Accepted t}) : B.loom.Config x :=
    ⟨B.records t.1, (B.valid_iff hb h _).mpr t.2⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ e => Subtype.ext (B.records_inj x (congrArg Subtype.val e))
    · rintro ⟨m,hm⟩
      obtain ⟨t,rfl⟩ := h.extract _ _ hm
      exact ⟨⟨t,(B.valid_iff hb h _).mp hm⟩, rfl⟩
  rw [Loom.val, ← finsum_comp_equiv (Equiv.ofBijective _ hg), finsum_eq_sum_of_fintype]
  calc
    _ = ∑ t : B.Deal x, if B.Accepted t then B.loom.term (B.records t) else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) (fun t => B.loom.term (B.records t))).symm
    _ = _ := by
      simp_rw [B.records_term]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro c _
      unfold bundleValue
      apply Finset.sum_congr
      · ext; simp
      · intros; rfl
end Bus
end OAT.Tensor.Diagonal
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseABus

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseAWeave
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal
namespace Bus
variable {s : Scale} {B : Bus s}
theorem linked {V : Type} {G : Map V} {f : V → B.Record}
    (h : B.loom.Woven G f) (d : Dart V) :
    B.Linked (onDart f d) (onDart f (G.flip d)) :=
  (h d.1).2 d.2
theorem Linked.slot {d d' : Dart B.Record}
    (h : B.Linked d d') {i j} (hd : B.Slot (B.forget d) i j) :
    d'.1.1.1 = s.neighbor d.1.1.1 i ∧
    B.Slot (B.forget d') i j.rev ∧
    d'.1.1.2.2 = d.1.1.2.2 ∧ B.kit.bit d.1.2 = B.kit.bit d'.1.2 := by
  rcases h with h | ⟨i', ⟨⟨j', h₁,h₂⟩,hbit,_⟩,hpid,hpin⟩
  · exact (h.1.1 ⟨i,j,hd⟩).elim
  · have : (i,j) = (i',j') :=
      s.cableTerm_injective s.headerLen (Option.some.inj (hd.1.symm.trans h₁.1))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj this
    exact ⟨hpid,h₂,hpin,hbit⟩
structure Snapshot (B : Bus s) (x : s.Input) where
  V : Type
  [finite : Finite V]
  G : Map V
  f : V → B.Record
  woven : B.loom.Woven G f
  inputs : B.loom.Inputs x (Multiset.tab f)
namespace Snapshot
noncomputable instance _inst_snap_fin {s : Scale} {B : Bus s} {x : s.Input} (S : Snapshot B x) : Finite S.V := S.finite
variable {x : s.Input} (S : Snapshot B x) (p : s.pid)
abbrev Local := {v : S.V // (S.f v).1.1 = p}
abbrev head (v : S.Local p) := (S.f v).1
abbrev tile (v : S.Local p) := (S.f v).2
def inner : Map (S.Local p) := S.G.induce _
abbrev terminal (v : S.Local p) := B.kit.terminal (S.tile p v)
theorem inner_flip (d : Dart (S.Local p)) :
    let d' := (S.inner p).flip d
    S.head p d'.1 = S.head p d.1 ∧ B.Fits (onDart (S.tile p) d) (onDart (S.tile p) d') := by
  dsimp only
  let a : Dart S.V := (d.1, d.2)
  have h : B.Linked (S.f d.1, d.2) (S.f (S.G.flip a).1, (S.G.flip a).2) := linked S.woven a
  unfold inner
  rcases h with ⟨hfit,hh⟩ | ⟨i,hbridge,hpid,_⟩
  · have hp : (S.f (S.G.flip a).1).1.1 = p := (congrArg Prod.fst hh).trans d.1.property
    rw [S.G.induce_flip_of_pos _ d hp]
    exact ⟨hh,hfit.2⟩
  · have hp : (S.f (S.G.flip a).1).1.1 ≠ p := by
      rw [show _ = s.neighbor ((S.f d.1).1.1) i from hpid, d.1.property]
      intro h
      simpa [Scale.neighbor] using congrFun h i
    rw [S.G.induce_flip_of_neg _ d hp]
    exact ⟨rfl,hbridge.2.2⟩
theorem inner_match :
    (S.inner p).Match (onPorts B.kit.sock (S.tile p)) :=
  fun d => (S.inner_flip p d).2
abbrev Rooted (v : S.Local p) := S.terminal p v = some B.root
theorem rooted :
    ∃ v : S.Local p, S.Rooted p v ∧ (S.head p v).2.1 = x p ∧
      ∀ w, S.Rooted p w → w = v := by
  let R := {v : S.V // B.marked (S.f v).2}
  have he :
      Multiset.tab (fun v : R => ((S.f v).1.1, (S.f v).1.2.1)) =
        Multiset.tab (fun q => (q, x q)) := by
    have := S.inputs
    rw [Loom.Inputs, Multiset.filter_tab, Multiset.map_tab] at this
    exact this
  obtain ⟨e,he⟩ := Multiset.tab_eq_iff.mp he
  let u := e.symm p
  have hu : e u = p := e.apply_symm_apply p
  have hu' := he u
  rw [hu] at hu'
  refine ⟨⟨u, congrArg Prod.fst hu'⟩, (B.marked_iff _).mp u.property, congrArg Prod.snd hu', ?_⟩
  intro w hw
  let v : R := ⟨w,(B.marked_iff _).mpr hw⟩
  have hv : e v = p := (congrArg Prod.fst (he v)).symm.trans w.property
  exact Subtype.ext (congrArg (fun w : R => w.val) (e.injective (hv.trans hu.symm)))
theorem roots : B.kit.roots (Multiset.tab (S.tile p)) = 1 := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,_,h⟩ := S.rooted p
  exact ⟨⟨fun a b => Subtype.ext ((h _ a.2).trans (h _ b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩
theorem panel : (S.inner p).Panel (S.terminal p) := by
  obtain ⟨v,_⟩ := S.rooted p
  exact (B.kit.toKnit.sound ⟨v⟩ _ _ (S.inner_match p) (S.roots p).le).2
def pin := (S.head p ((S.panel p).root B.root)).2.2
theorem head_eq (v : S.Local p) : S.head p v = (p, x p, S.pin p) := by
  have hc (w : S.Local p) : S.head p v = S.head p w :=
    ((S.panel p).preconn v w).const _ (fun d => (S.inner_flip p d).1.symm)
  obtain ⟨w,_,hb,_⟩ := S.rooted p
  exact Prod.ext v.property (Prod.ext
    (show (S.head p v).2.1 = x p from hc w ▸ hb)
    (congrArg (fun h => h.2.2) (hc _)))
def line : s.Cables :=
  fun i j => B.kit.bit (S.tile p ((S.panel p).root (s.cable i j)))
theorem pair (i : Fin s.L) (j : Fin s.n) :
    S.line p i j = S.line (s.neighbor p i) i j.rev ∧ S.pin (s.neighbor p i) = S.pin p := by
  let v := (S.panel p).root (s.cable i j)
  let a : Dart S.V := (v, 0)
  obtain ⟨hq,hs,hpin,hbit⟩ :=
    (linked S.woven a).slot ⟨(S.panel p).terminal_root (s.cable i j), rfl⟩
  change (S.f (S.G.flip a).1).1.1 = s.neighbor (S.f v).1.1 i at hq
  rw [v.property] at hq
  let w : S.Local (s.neighbor p i) := ⟨_,hq⟩
  have hw : w = (S.panel _).root (s.cable i j.rev) := (S.panel _).eq_root hs.1
  constructor
  · unfold line
    rw [← hw]
    exact hbit
  · change (S.head _ w).2.2 = (S.head _ v).2.2 at hpin
    rw [S.head_eq, S.head_eq] at hpin
    exact hpin
def call : s.Call :=
  ⟨S.pin s.origin, S.line, fun p i j => (S.pair p i j).1⟩
theorem head_call (v : S.Local p) : S.head p v = s.header x S.call p := by
  have e := s.neighbor_const S.pin (fun p i => (S.pair p i ⟨0,s.n_pos⟩).2) p s.origin
  rw [S.head_eq, e]
  rfl
theorem valid : B.kit.Valid (s.query x S.call p) (Multiset.tab (S.tile p)) := by
  refine ⟨bal_tab.mpr ⟨_,S.inner_match p⟩, S.roots p, Knit.exposes_tab.mpr ?_⟩
  intro v t hv
  unfold Scale.query
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · rw [s.ask_early, Scale.invoke, ← S.head_call p v]
    exact (S.woven v).1 a hv
  · rw [s.ask_cable, (S.panel p).eq_root hv]
    rfl
def deal : B.Deal x := ⟨S.call, fun p => ⟨_, S.valid p⟩⟩
theorem deal_records : B.records S.deal = Multiset.tab S.f := by
  let e : Sigma S.Local ≃ S.V := Equiv.sigmaFiberEquiv _
  rw [← Multiset.tab_reindex e S.f, Multiset.tab_sigma, Multiset.sum_tab, records]
  apply Finset.sum_congr rfl
  intro p _
  change (Multiset.tab (S.tile p)).map (Prod.mk (s.header x S.call p)) =
    Multiset.tab (fun v : S.Local p => S.f v)
  rw [Multiset.map_tab]
  apply congrArg
  funext v
  rw [← S.head_call p v]
end Snapshot
theorem extract (x : s.Input) (m : Multiset B.Record)
    (hm : B.loom.Valid x m) : ∃ t : B.Deal x, B.records t = m := by
  obtain ⟨V,_,f,G,rfl,h⟩ := hm.weavable
  let S : Snapshot B x := ⟨V,G,f,h,hm.inputs⟩
  exact ⟨S.deal, S.deal_records⟩
variable {x : s.Input}
structure Run (t : B.Deal x) where
  V : s.pid → Type
  [finite (p : s.pid) : Finite (V p)]
  tile (p : s.pid) : V p → B.kit.R
  G (p : s.pid) : Map (V p)
  fits (p : s.pid) : (G p).Match (onPorts B.kit.sock (tile p))
  tab (p : s.pid) : Multiset.tab (tile p) = (t.2 p).rows
namespace Run
noncomputable instance _inst_run_fin {s : Scale} {B : Bus s} {x : s.Input} {t : B.Deal x} (r : Run t) (p : s.pid) : Finite (r.V p) := r.finite p
theorem exists_run (t : B.Deal x) : Nonempty (Run t) := by
  choose V _ f hf using (fun p => Multiset.exists_tab (t.2 p).rows)
  choose G hG using (fun p => (t.2 p).valid.exists_match (hf p))
  exact ⟨⟨V,f,G,hG,hf⟩⟩
open Map
variable {t : B.Deal x} (r : Run t) (p : s.pid)
def f (v : Sigma r.V) : B.Record :=
  (s.header x t.1 v.1, r.tile v.1 v.2)
theorem tab_f : Multiset.tab r.f = B.records t := by
  rw [Multiset.tab_sigma, Multiset.sum_tab, records]
  simp_rw [← r.tab, Multiset.map_tab]
  rfl
theorem inj : Function.Injective r.f := by
  rintro ⟨p,v⟩ ⟨q,w⟩ h
  have : p = q := congrArg (fun x => x.1.1) h
  subst q
  exact congrArg _ ((t.2 p).valid.inj (r.tab p) (congrArg Prod.snd h))
theorem panel : (r.G p).Panel (B.kit.terminal ∘ r.tile p) :=
  ((t.2 p).valid.sound (r.tab p) (r.fits p)).2
abbrev map : Map (Sigma r.V) := s.joinCables r.panel
theorem bit {v : r.V p} {a} (hv : B.kit.terminal (r.tile p v) = some a) :
    B.kit.bit (r.tile p v) = s.ask (s.invoke x t.1 p) a := by
  apply (t.2 p).valid.exposes _ _ a hv
  rw [← r.tab]
  exact Multiset.mem_tab.mpr ⟨v,rfl⟩
theorem preamble (v : Sigma r.V) : B.Preamble (r.f v) := by
  intro a hv
  exact (r.bit _ hv).trans (s.ask_early ..)
abbrev plug (d : Dart (r.V p)) := onDart r.f (embedDart p d)
abbrev stub := s.cableStub r.panel p
theorem slot (i j) :
    B.Slot (B.forget (r.plug p (r.stub p (i,j)))) i j :=
  ⟨(r.panel p).terminal_root _, rfl⟩
theorem eq_stub {d : Dart (r.V p)} {i j}
    (hs : B.Slot (B.forget (r.plug p d)) i j) :
    d = r.stub p (i,j) :=
  Prod.ext ((r.panel p).eq_root hs.1) hs.2
theorem bit_stub (i j) :
    B.kit.bit (r.plug p (r.stub p (i,j))).1.2 = t.1.2.val p i j :=
  (r.bit _ (r.slot p i j).1).trans (s.ask_cable ..)
theorem link_forward (d : Dart (r.V p)) :
    B.Linked (r.plug p d) (onDart r.f (r.map.flip (embedDart p d))) := by
  by_cases hd : d ∈ Set.range (r.stub p)
  · obtain ⟨⟨i,j⟩,rfl⟩ := hd
    rw [s.joinCables_flip_stub]
    let q := s.neighbor p i
    refine .inr ⟨i, ⟨⟨j,r.slot p i j,r.slot q i _⟩, ?_, ?_⟩, rfl,rfl⟩
    · exact (r.bit_stub p i j).trans ((t.1.2.property p i j).trans (r.bit_stub q i _).symm)
    · have h := r.fits p (r.stub p (i,j))
      rw [show (r.G p).flip (r.stub p (i,j)) = _ from (r.panel p).flip_root _] at h
      exact h
  · rw [s.joinCables_flip_other r.panel p d hd]
    refine .inl ⟨⟨?_, r.fits p d⟩,rfl⟩
    rintro ⟨i,j,h⟩
    exact hd ⟨_, (r.eq_stub p h).symm⟩
theorem link_back {d : Dart (r.V p)} (q : s.pid) {d' : Dart (r.V q)}
    (h : B.Linked (r.plug p d) (r.plug q d')) :
    embedDart q d' = r.map.flip (embedDart p d) := by
  rcases h with ⟨⟨hn,hf⟩,hh⟩ | ⟨i,⟨⟨j,hs,hs'⟩,_⟩,hq,_⟩
  · have : q = p := congrArg Prod.fst hh
    subst q
    have hn' : d ∉ Set.range (r.stub p) := by
      rintro ⟨⟨i,j⟩,rfl⟩
      exact hn ⟨i,j,r.slot p i j⟩
    rw [s.joinCables_flip_other r.panel p d hn']
    apply congrArg
    exact (t.2 p).valid.sock_inj (r.tab p) (Eq.trans hf (r.fits p d).symm)
  · change q = s.neighbor p i at hq
    subst q
    rw [r.eq_stub _ hs, r.eq_stub _ hs', s.joinCables_flip_stub]
theorem woven : B.loom.Woven r.map r.f := by
  rintro ⟨p,v⟩
  exact ⟨r.preamble _, fun u => r.link_forward p (v,u)⟩
theorem unique (H : Map (Sigma r.V)) (h : B.loom.Woven H r.f) : H = r.map := by
  apply Map.ext
  funext d
  have h := linked h d
  generalize H.flip d = e at *
  rcases d with ⟨⟨p,v⟩,i⟩
  rcases e with ⟨⟨q,w⟩,j⟩
  exact r.link_back p (d := (v,i)) q (d' := (w,j)) h
theorem neat [SparseGenus] : B.loom.Neat r.map r.f where
  woven := r.woven
  inj := r.inj
  unique := r.unique
  preconn := s.joinCables_preconn _
  sparse := SparseGenus.sparse (s.joinCables_limited _)
end Run
theorem correct [SparseGenus] (B : Bus s) : B.Correct where
  neat x t := by
    obtain ⟨r⟩ := Run.exists_run t
    exact ⟨_, _, _, _, r.tab_f, r.neat⟩
  extract := extract
end Bus
end OAT.Tensor.Diagonal
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseAWeave

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseASpeed
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
open Codec
abbrev Scale.loomBudget (s : Scale) := s.B (10^20)
namespace Loom
variable {s : Scale}
structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast (s.mesoWidth) (s.loomBudget)
  test : Test (s.mesoWidth) row.env.src (s.loomBudget) L.test
  mark : Bit (s.mesoWidth) row.src (s.loomBudget) L.mark
  label : (Soup.inputCodec s).Easy (s.mesoWidth) row.src (s.loomBudget) L.label
  weight : Digits (s.mesoWidth) row.src (s.loomBudget) L.weight
  exp : Digits (s.mesoWidth) row.src (s.loomBudget) L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^(s.loomBudget)
  charge (d) : Digits (s.mesoWidth) row.src (s.loomBudget) (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^(s.loomBudget)
variable {L : Loom s} {row : Codec L.R}
private theorem row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast (s.mesoWidth) (s.B (10^200)) := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy (s.mesoWidth) src 0 id := .id _
  have first : row.env.Easy (s.mesoWidth) src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : (((Codec.fin s.mesoNames)).prod P.sep.codec).env.Easy (s.mesoWidth) src 0
      (fun e : σ => e.map fun p => (P.name p.1,p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  exact (((h.row_fast.prod P.sep.fast).env).subtype t).mono (by
    simp only [Nat.mul_zero, Nat.zero_add]; exact (Nat.le_trans (BoundCore.R_add s true (5 * (s.loomBudget + s.mesoBudget + 1) + 24 + (s.loomBudget + s.mesoBudget + 1)) 1 { n := 0, b := (10 ^ 100), t := 0, c := 19 } 19 1 (BoundCore.R_add s true (5 * (s.loomBudget + s.mesoBudget + 1) + 24) (s.loomBudget + s.mesoBudget + 1) { n := 0, b := (10 ^ 100), t := 0, c := 16 } 16 3 (BoundCore.R_add s true (5 * (s.loomBudget + s.mesoBudget + 1)) 24 { n := 0, b := (10 ^ 100), t := 0, c := 15 } 15 1 (BoundCore.R_mul s true 5 (s.loomBudget + s.mesoBudget + 1) { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 100), t := 0, c := 3 } (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (BoundCore.R_add s true (s.loomBudget + s.mesoBudget) 1 { n := 0, b := (10 ^ 100), t := 0, c := 2 } 2 1 (BoundCore.R_add s true s.loomBudget s.mesoBudget { n := 0, b := (10 ^ 100), t := 0, c := 1 } 1 1 (BoundCore.R_trans true s.loomBudget (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 20), t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 100)) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 100)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 24 (BoundCore.v s { n := 0, b := 0, t := 0, c := 24 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 24 (BoundCore.v s { n := 0, b := 0, t := 0, c := 24 }) (BoundCore.v_lit s 24)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 24 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (s.loomBudget + s.mesoBudget) 1 { n := 0, b := (10 ^ 100), t := 0, c := 2 } 2 1 (BoundCore.R_add s true s.loomBudget s.mesoBudget { n := 0, b := (10 ^ 100), t := 0, c := 1 } 1 1 (BoundCore.R_trans true s.loomBudget (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 20), t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 100)) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 100)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 100), t := 0, c := 20 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
private theorem ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit (s.mesoWidth) S (s.loomBudget) b) (ha : (Soup.inputCodec s).Easy (s.mesoWidth) S (s.loomBudget) a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    ((bool.prod (Soup.inputCodec s))).Emits (s.mesoWidth) S ((s.loomBudget)+1+((s.loomBudget)+1)) (fun x => ticket (v (b x)) (a x)) := by
  have key (p : Bool) : ((bool.prod (Soup.inputCodec s))).Easy (s.mesoWidth) S ((s.loomBudget)+1) (fun x => (p,a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤ 2^((s.loomBudget)+1) := (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun x => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))
private theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast (s.mesoWidth) (s.loomBudget) := by
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  exact (fast_short (len.trans ((show s.B 1 ≤ (s.mesoWidth) by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1)) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1, t := 0, c := 1 } { n := 0, b := 1000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 1000) (BoundCore.v s { n := 0, b := 1000, t := 0, c := 1 }) (BoundCore.v_B s 1000))))).trans
    (le_max_right ..)))).mono (by exact (Nat.le_trans (BoundCore.R_add s true (tiny L.D).len 1 { n := 0, b := 1, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (tiny L.D).len (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) len (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1, t := 0, c := 2 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))))))
private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := ((bool.prod (Soup.inputCodec s))).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + (s.loomBudget) ≤ (s.loomBudget) := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : (s.loomBudget) ≤ (s.B (10^200)) := by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 20), t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200)))))
  have input : rowC.Easy (s.mesoWidth) rowC.src 0 id := .id _
  have self : color.env.Easy (s.mesoWidth) rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy (s.mesoWidth) rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := (Codec.fin s.mesoNames)
    coord := coord
    row_fast := row_fast h P hn
    key_fast := ?_
    coord_fast := ?_
    key_easy := (P.sep.key_easy.comp self.self.snd).mono (by
      rw [Nat.mul_zero, Nat.zero_add]; exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 100)) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 100))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 100), t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    exact (fast_fin _).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (Nat.clog 2 s.mesoNames + 3) 3 { n := 0, b := (10 ^ 20), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true (Nat.clog 2 s.mesoNames) 3 { n := 0, b := (10 ^ 20), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (Nat.clog 2 s.mesoNames) s.loomBudget (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) clog (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 20), t := 0, c := 6 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
  · have r : ((bool.prod (Soup.inputCodec s))).Fast (s.mesoWidth) (s.loomBudget) :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by rw [Nat.card_fin]; exact (Nat.le_trans (BoundCore.R_add s true (1 + (s.L + 1 + 1)) 1 { n := 0, b := 1000000, t := 0, c := 4 } 4 1 (BoundCore.R_add s true 1 (s.L + 1 + 1) { n := 0, b := 1000000, t := 0, c := 1 } 1 3 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.L + 1) 1 { n := 0, b := 1000000, t := 0, c := 2 } 2 1 (BoundCore.R_add s true s.L 1 { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 5 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))))))
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    exact (r.sum ((tiny_fast h).sum (d.prod d))).mono (by exact (Nat.le_trans (BoundCore.R_add s true (3 * (s.loomBudget + (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5))) 5 { n := 0, b := (10 ^ 100), t := 0, c := 114 } 114 1 (BoundCore.R_mul s true 3 (s.loomBudget + (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 100), t := 0, c := 38 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true s.loomBudget (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5) { n := 0, b := (10 ^ 100), t := 0, c := 1 } 1 37 (BoundCore.R_trans true s.loomBudget (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 20), t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1))) 5 { n := 0, b := (10 ^ 100), t := 0, c := 36 } 36 1 (BoundCore.R_mul s true 3 (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 100), t := 0, c := 12 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true s.loomBudget (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1) { n := 0, b := (10 ^ 100), t := 0, c := 1 } 1 11 (BoundCore.R_trans true s.loomBudget (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 20), t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1)) 1 { n := 0, b := (10 ^ 100), t := 0, c := 10 } 10 1 (BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1 + 3 + 1) (s.loomBudget + s.mesoBudget + 1 + 3 + 1) { n := 0, b := (10 ^ 100), t := 0, c := 5 } 5 5 (BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1 + 3) 1 { n := 0, b := (10 ^ 100), t := 0, c := 4 } 4 1 (BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1) 3 { n := 0, b := (10 ^ 100), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (s.loomBudget + s.mesoBudget) 1 { n := 0, b := (10 ^ 100), t := 0, c := 2 } 2 1 (BoundCore.R_add s true s.loomBudget s.mesoBudget { n := 0, b := (10 ^ 100), t := 0, c := 1 } 1 1 (BoundCore.R_trans true s.loomBudget (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 20), t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 100)) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 100)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1 + 3) 1 { n := 0, b := (10 ^ 100), t := 0, c := 4 } 4 1 (BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1) 3 { n := 0, b := (10 ^ 100), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (s.loomBudget + s.mesoBudget) 1 { n := 0, b := (10 ^ 100), t := 0, c := 2 } 2 1 (BoundCore.R_add s true s.loomBudget s.mesoBudget { n := 0, b := (10 ^ 100), t := 0, c := 1 } 1 1 (BoundCore.R_trans true s.loomBudget (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 20), t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 100)) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 100)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := (10 ^ 100), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 100), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 100), t := 0, c := 115 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits (s.mesoWidth) rowC.src (s.loomBudget) (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by rw [← Nat.card_eq_fintype_card]; exact (Nat.le_trans (BoundCore.R_trans true (Nat.card L.D) (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) h.dim (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1, t := 0, c := 1 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))))))
    have p (i) : (dart.prod dart).Easy (s.mesoWidth) rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    exact (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.loomBudget + 1 + (s.loomBudget + 1)) (s.loomBudget + 4 * (1 + 1)) { n := 0, b := (10 ^ 20), t := 0, c := 4 } 4 2 (BoundCore.R_add s true (s.loomBudget + 1) (s.loomBudget + 1) { n := 0, b := (10 ^ 20), t := 0, c := 2 } 2 2 (BoundCore.R_add s true s.loomBudget 1 { n := 0, b := (10 ^ 20), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true s.loomBudget 1 { n := 0, b := (10 ^ 20), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_add s true s.loomBudget (4 * (1 + 1)) { n := 0, b := (10 ^ 20), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (BoundCore.R_trans true (4 * (1 + 1)) (BoundCore.v s { n := 0, b := 0, t := 0, c := 8 }) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.R_mul s true 4 (1 + 1) { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true 4 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v_lit s 4)) (BoundCore.R_add s true 1 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 8 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 20), t := 0, c := 6 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono
      (by exact (Nat.le_trans (BoundCore.R_add s true (s.loomBudget + 1) (s.loomBudget + 1) { n := 0, b := (10 ^ 20), t := 0, c := 2 } 2 2 (BoundCore.R_add s true s.loomBudget 1 { n := 0, b := (10 ^ 20), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true s.loomBudget 1 { n := 0, b := (10 ^ 20), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 20), t := 0, c := 4 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames :=
    Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fastA h P ((easy_embedFin_iff hm).mpr), P.soup_val hr⟩
end Loom
end OAT.Tensor.Diagonal
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseASpeed

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoomHost
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal
namespace Bus
variable {s : Scale}
structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D
variable {B : Bus s}
open Codec
abbrev recordCodec (B : Bus s) : Codec B.Record :=
  s.headerCodec.prod (tiny _)
namespace Small
theorem tile_len (h : B.Small) : (tiny B.kit.R).len ≤ s.B 200 := by
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
  exact h.rows
theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 (s.mesoWidth) :=
  le_trans (by exact (Nat.le_trans (BoundCore.R_trans true (tiny B.kit.R).len (s.B 200) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (tile_len h) (BoundCore.R_of_eq true (s.B 200) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (BoundCore.v_B s 200))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 200, t := 0, c := 1 } { n := 0, b := 1000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 1000) (BoundCore.v s { n := 0, b := 1000, t := 0, c := 1 }) (BoundCore.v_B s 1000))))) (le_max_right _ (s.mesoWidth))
variable {σ : Type} {S : Signals σ}
theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy (s.mesoWidth) S 0 r) :
    Test (s.mesoWidth) S (s.B (10^9)) (fun x => B.Preamble (r x)) := by
  have first (a) : Bit (s.mesoWidth) S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    exact (Nat.le_trans (BoundCore.R_mul s true s.headerLen (0 + 1 + (0 + 1 + 0 + 1) + 1 + 1) { n := 0, b := 1000000, t := 0, c := 4 } { n := 0, b := 0, t := 0, c := 5 } (BoundCore.R_trans true s.headerLen (3 * s.L + 2) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 4 }) hl (BoundCore.R_add s true (3 * s.L) 2 { n := 0, b := 1000000, t := 0, c := 3 } 3 1 (BoundCore.R_mul s true 3 s.L { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 1000000, t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_add s true (0 + 1 + (0 + 1 + 0 + 1) + 1) 1 { n := 0, b := 0, t := 0, c := 4 } 4 1 (BoundCore.R_add s true (0 + 1 + (0 + 1 + 0 + 1)) 1 { n := 0, b := 0, t := 0, c := 3 } 3 1 (BoundCore.R_add s true (0 + 1) (0 + 1 + 0 + 1) { n := 0, b := 0, t := 0, c := 1 } 1 2 (BoundCore.R_add s true 0 1 { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_add s true (0 + 1 + 0) 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_add s true (0 + 1) 0 { n := 0, b := 0, t := 0, c := 1 } 1 0 (BoundCore.R_add s true 0 1 { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 20 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)))))
theorem link (h : B.Small) {d d' : σ → Dart B.Record}
    (hd : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d)
    (hd' : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d') :
    Test (s.mesoWidth) S (s.B (10^10)) (fun x => B.Linked (d x) (d' x)) := by
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test (s.mesoWidth) S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ (s.mesoWidth)
      exact (Nat.le_trans (BoundCore.R_add s true ((tiny B.kit.R).len + 2) ((tiny B.kit.R).len + 2) { n := 0, b := 200, t := 0, c := 2 } 2 2 (BoundCore.R_add s true (tiny B.kit.R).len 2 { n := 0, b := 200, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (tiny B.kit.R).len (s.B 200) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (tile_len h) (BoundCore.R_of_eq true (s.B 200) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (BoundCore.v_B s 200))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 200, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (tiny B.kit.R).len 2 { n := 0, b := 200, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (tiny B.kit.R).len (s.B 200) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (tile_len h) (BoundCore.R_of_eq true (s.B 200) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (BoundCore.v_B s 200))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 200, t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 200, t := 0, c := 4 } { n := 0, b := 1000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 1000) (BoundCore.v s { n := 0, b := 1000, t := 0, c := 1 }) (BoundCore.v_B s 1000))))) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    exact (Nat.le_trans (BoundCore.R_add s true (1 + s.headerCodec.len * (0 + 0 + 2) + 1 + s.L * (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1)) 1 { n := 0, b := 2000000, t := 0, c := 14 } 14 1 (BoundCore.R_add s true (1 + s.headerCodec.len * (0 + 0 + 2) + 1) (s.L * (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1)) { n := 0, b := 2000000, t := 0, c := 1 } 1 13 (BoundCore.R_trans true (1 + s.headerCodec.len * (0 + 0 + 2) + 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 10 }) (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 1 }) (BoundCore.R_add s true (1 + s.headerCodec.len * (0 + 0 + 2)) 1 { n := 0, b := 1000000, t := 0, c := 9 } 9 1 (BoundCore.R_add s true 1 (s.headerCodec.len * (0 + 0 + 2)) { n := 0, b := 1000000, t := 0, c := 1 } 1 8 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true s.headerCodec.len (0 + 0 + 2) { n := 0, b := 1000000, t := 0, c := 4 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_trans true s.headerCodec.len (3 * s.L + 2) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 4 }) (Scale.header_len s) (BoundCore.R_add s true (3 * s.L) 2 { n := 0, b := 1000000, t := 0, c := 3 } 3 1 (BoundCore.R_mul s true 3 s.L { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 1000000, t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_add s true (0 + 0) 2 { n := 0, b := 0, t := 0, c := 0 } 0 2 (BoundCore.R_add s true 0 0 { n := 0, b := 0, t := 0, c := 0 } 0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 10 } { n := 0, b := 2000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true s.L (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 13 } (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_add s true (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1) 1 { n := 0, b := 1000000, t := 0, c := 12 } 12 1 (BoundCore.R_add s true (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1)) 1 { n := 0, b := 1000000, t := 0, c := 11 } 11 1 (BoundCore.R_add s true 1 (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) { n := 0, b := 1000000, t := 0, c := 1 } 1 10 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2)) 1 { n := 0, b := 1000000, t := 0, c := 9 } 9 1 (BoundCore.R_add s true (s.pidCodec.len * (0 + (0 + 1) + 2)) (s.pinCodec.len * (0 + 0 + 2)) { n := 0, b := 1000000, t := 0, c := 3 } 3 6 (BoundCore.R_mul s true s.pidCodec.len (0 + (0 + 1) + 2) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_trans true s.pidCodec.len s.L (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (Eq.le (Scale.pid_len s)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000))) (BoundCore.R_add s true (0 + (0 + 1)) 2 { n := 0, b := 0, t := 0, c := 1 } 1 2 (BoundCore.R_add s true 0 (0 + 1) { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_add s true 0 1 { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (BoundCore.R_mul s true s.pinCodec.len (0 + 0 + 2) { n := 0, b := 1000000, t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_trans true s.pinCodec.len (2 * s.L + 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) (Scale.pin_len s) (BoundCore.R_add s true (2 * s.L) 1 { n := 0, b := 1000000, t := 0, c := 2 } 2 1 (BoundCore.R_mul s true 2 s.L { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_add s true (0 + 0) 2 { n := 0, b := 0, t := 0, c := 0 } 0 2 (BoundCore.R_add s true 0 0 { n := 0, b := 0, t := 0, c := 0 } 0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 2000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 2000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 2000000, t := 0, c := 15 } { n := 0, b := 10000000000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 10)) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.v_B s 10000000000)))))
theorem test (h : B.Small) :
    Test (s.mesoWidth) B.recordCodec.env.src (s.loomBudget) B.loom.test := by
  have hr : B.recordCodec.env.Easy (s.mesoWidth) B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]; exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 9) + 4 * (s.B (10 ^ 10) + 1)) 1 { n := 0, b := 10000000000, t := 0, c := 9 } 9 1 (BoundCore.R_add s true (s.B (10 ^ 9)) (4 * (s.B (10 ^ 10) + 1)) { n := 0, b := 10000000000, t := 0, c := 1 } 1 8 (BoundCore.R_trans true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 1 } { n := 0, b := 10000000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true 4 (s.B (10 ^ 10) + 1) { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := 10000000000, t := 0, c := 2 } (BoundCore.R_of_eq true 4 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v_lit s 4)) (BoundCore.R_add s true (s.B (10 ^ 10)) 1 { n := 0, b := 10000000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 10)) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.v_B s 10000000000)) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 10000000000, t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 10000000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 10000000000, t := 0, c := 10 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))))))
theorem pin_bound (i : s.Pin) : (i.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.isLt
theorem step_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  have h₁ : (B.gate.slope d).natAbs ≤ 1 := by
    apply Int.ofNat_le.mp; simpa using h.slope d
  exact (Nat.mul_le_mul h₁ (pin_bound i)).trans_eq (Nat.one_mul _)
theorem offset_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.offset i d).natAbs ≤ s.D + s.D := by
  have h₂ : (B.gate.limit d).natAbs ≤ s.D := by
    apply Int.ofNat_le.mp; simpa using h.limit d
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h.step_bound i d) h₂)
theorem charge_tile (h : B.Small) (t : B.kit.R) (d : B.D) :
    (B.kit.charge t d).natAbs ≤ 2^(s.B 1) := by
  have : ((B.kit.charge t d).natAbs : ℤ) ≤ ((2^(s.B 1) : ℕ) : ℤ) := by
    simpa using h.charge t d
  exact Int.ofNat_le.mp this
theorem exp_bound (h : B.Small) (r : B.Record) :
    (B.loom.exp r).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · rw [Scale.shift, Int.natAbs_neg]
      exact pin_bound _
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by exact (Nat.le_trans (BoundCore.R_trans true (s.D + 2 ^ s.B 1) (Nat.pow 2 ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 })) (BoundCore.L_add s.D (2 ^ s.B 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (BoundCore.R_trans true (2 ^ s.B 1) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (BoundCore.L_pow s true 2 (s.B 1) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 2 } (Eq.refl true)))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }).add 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) 1 { n := 0, b := 1000000, t := 0, c := 2 } 2 1 (Nat.le_refl (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 3 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 9)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)))))))
theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by exact (Nat.le_trans (BoundCore.R_trans true (2 ^ s.B 1 + (s.D + s.D)) (Nat.pow 2 ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 4 })) (BoundCore.L_add (2 ^ s.B 1) (s.D + s.D) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) (BoundCore.R_trans true (2 ^ s.B 1) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 })) (BoundCore.L_pow s true 2 (s.B 1) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 3 } (Eq.refl true))))) (BoundCore.R_trans true (s.D + s.D) (Nat.pow 2 ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 })) (BoundCore.L_add s.D s.D (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }).add 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) 1 { n := 0, b := 1000000, t := 0, c := 2 } 2 1 (Nat.le_refl (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }).add 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 4 }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) 1 { n := 0, b := 1000000, t := 0, c := 3 } 3 1 (Nat.le_refl (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 4 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 9)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)))))))
theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy (s.mesoWidth) src 0 id := .id _
  have mark : Bit (s.mesoWidth) src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test (s.mesoWidth) src (s.B (10^9)) (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      exact (Nat.le_trans (BoundCore.R_add s true (1 + s.L * (0 + 2)) 1 { n := 0, b := 1000000, t := 0, c := 3 } 3 1 (BoundCore.R_add s true 1 (s.L * (0 + 2)) { n := 0, b := 1000000, t := 0, c := 1 } 1 2 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true s.L (0 + 2) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_add s true 0 2 { n := 0, b := 0, t := 0, c := 0 } 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 4 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)))))
  have shift : Digits (s.mesoWidth) src (s.B (10^10)) (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg (s.B (10^9))
      (fun _ => (pin_bound _).trans (by exact (Nat.le_trans (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 9)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)))))))).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (0 + 3) { n := 0, b := 1000000000, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true (s.B (10 ^ 9)) 2 { n := 0, b := 1000000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true 0 3 { n := 0, b := 0, t := 0, c := 0 } 0 3 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 6 } { n := 0, b := 10000000000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 10)) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.v_B s 10000000000)))))
  have offset (d : B.D) : Digits (s.mesoWidth) src (s.B (10^12)) (fun t => B.offset t.1.2.2 d) := by
    have a : Digits (s.mesoWidth) src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits (s.mesoWidth) src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift (s.B (10^9)) (fun _ => (h.step_bound _ d).trans (by exact (Nat.le_trans (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 9)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)))))))
    exact (c.sub b (s.B (10^9)) (fun _ => (h.offset_bound _ d).trans (by exact (Nat.le_trans (BoundCore.R_trans true (s.D + s.D) (Nat.pow 2 ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 })) (BoundCore.L_add s.D s.D (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }).add 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) 1 { n := 0, b := 1000000, t := 0, c := 2 } 2 1 (Nat.le_refl (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 3 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 9)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)))))))).mono
      (by exact (Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) + 0 + 3) { n := 0, b := 1000000000, t := 0, c := 2 } { n := 0, b := 11000000000, t := 0, c := 5 } (BoundCore.R_add s true (s.B (10 ^ 9)) 2 { n := 0, b := 1000000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) + 0) 3 { n := 0, b := 11000000000, t := 0, c := 4 } 4 1 (BoundCore.R_add s true ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2))) 0 { n := 0, b := 11000000000, t := 0, c := 4 } 4 0 (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) { n := 0, b := 1000000000, t := 0, c := 2 } { n := 0, b := 10000000000, t := 0, c := 2 } (BoundCore.R_add s true (s.B (10 ^ 9)) 2 { n := 0, b := 1000000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (0 + s.B (10 ^ 10)) (3 * (s.B (10 ^ 9) + 2)) { n := 0, b := 10000000000, t := 0, c := 1 } 1 1 (BoundCore.R_add s true 0 (s.B (10 ^ 10)) { n := 0, b := 10000000000, t := 0, c := 0 } 0 1 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 10000000000, t := 0, c := 0 })) (BoundCore.R_of_eq true (s.B (10 ^ 10)) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.v_B s 10000000000))) (BoundCore.R_trans true (3 * (s.B (10 ^ 9) + 2)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 6 }) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.R_mul s true 3 (s.B (10 ^ 9) + 2) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 1000000000, t := 0, c := 2 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B (10 ^ 9)) 2 { n := 0, b := 1000000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 6 } { n := 0, b := 10000000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := 11000000000, t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 11000000000, t := 0, c := 0 }))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := 11000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 11000000000, t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 12000000000, t := 0, c := 10 } { n := 0, b := 1000000000000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 12)) (BoundCore.v s { n := 0, b := 1000000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000000)))))
  have zero : Digits (s.mesoWidth) src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits (s.mesoWidth) src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^(s.B (10^9)) ≤ 2^(s.loomBudget) := by exact (Nat.le_trans (BoundCore.L_pow s true 2 (s.B (10 ^ 9)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000, t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 1 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 s.loomBudget { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))))))
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono
      (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 9) + ((tiny B.kit.R).len + 1)) 1 { n := 0, b := 1000000000, t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B (10 ^ 9)) ((tiny B.kit.R).len + 1) { n := 0, b := 1000000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)) (BoundCore.R_trans true ((tiny B.kit.R).len + 1) (BoundCore.v s { n := 0, b := 200, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.R_add s true (tiny B.kit.R).len 1 { n := 0, b := 200, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (tiny B.kit.R).len (s.B 200) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (tile_len h) (BoundCore.R_of_eq true (s.B 200) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (BoundCore.v_B s 200))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 200, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 200, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 200, t := 0, c := 2 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 3 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))))))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; exact (Nat.le_trans (BoundCore.R_add s true 0 1 { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))))))
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) (s.B (10^9)) h.exp_bound).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1 + 1 + 2) { n := 0, b := 1000000000, t := 0, c := 2 } { n := 0, b := 10000000000, t := 0, c := 5 } (BoundCore.R_add s true (s.B (10 ^ 9)) 2 { n := 0, b := 1000000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1 + 1) 2 { n := 0, b := 10000000000, t := 0, c := 4 } 4 1 (BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1) 1 { n := 0, b := 10000000000, t := 0, c := 3 } 3 1 (BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0) 1 { n := 0, b := 10000000000, t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10)) 0 { n := 0, b := 10000000000, t := 0, c := 2 } 2 0 (BoundCore.R_add s true (s.B (10 ^ 9)) (s.B (10 ^ 10)) { n := 0, b := 10000000000, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 1 } { n := 0, b := 10000000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 10)) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.v_B s 10000000000))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 10000000000, t := 0, c := 0 }))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 10000000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 10000000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 10000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 10000000000, t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 11000000000, t := 0, c := 10 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))))))
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits (s.mesoWidth) src ((s.B (10^9))+(s.B (10^12))+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus (s.B (10^9)) (fun t => h.charge_bound t d)).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (1 + (s.B (10 ^ 9) + s.B (10 ^ 12) + 0 + 1) + 2) { n := 0, b := 1000000000, t := 0, c := 2 } { n := 0, b := 1000000000000, t := 0, c := 5 } (BoundCore.R_add s true (s.B (10 ^ 9)) 2 { n := 0, b := 1000000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (1 + (s.B (10 ^ 9) + s.B (10 ^ 12) + 0 + 1)) 2 { n := 0, b := 1000000000000, t := 0, c := 4 } 4 1 (BoundCore.R_add s true 1 (s.B (10 ^ 9) + s.B (10 ^ 12) + 0 + 1) { n := 0, b := 1000000000000, t := 0, c := 1 } 1 3 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 12) + 0) 1 { n := 0, b := 1000000000000, t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 12)) 0 { n := 0, b := 1000000000000, t := 0, c := 2 } 2 0 (BoundCore.R_add s true (s.B (10 ^ 9)) (s.B (10 ^ 12)) { n := 0, b := 1000000000000, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s { n := 0, b := 1000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000000, t := 0, c := 1 } { n := 0, b := 1000000000000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 12)) (BoundCore.v s { n := 0, b := 1000000000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000000000))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := 1000000000000, t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 1000000000000, t := 0, c := 0 }))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000000000, t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000000000, t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1001000000000, t := 0, c := 10 } { n := 0, b := (10 ^ 20), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s { n := 0, b := (10 ^ 20), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 20))))))
end Small
end Bus
end OAT.Tensor.Diagonal
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoomHost

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLRealize
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
variable {J : Type}
namespace WirePlan
abbrev Ref (I : Type) (k : ℕ) := Bool ⊕ I ⊕ Fin k
def read (u : I → Bool) (t : Fin k → Bool) : Ref I k → Bool :=
  Sum.elim id (Sum.elim u t)
end WirePlan
open WirePlan (Ref read)
structure WirePlan (I J : Type) (w k : ℕ) where
  arg : Fin k → Fin (max 4 w) → Ref I k
  op : Fin k → (Fin (max 4 w) → Bool) → Bool
  out : J → Ref I k
  trace : (I → Bool) → Fin k → Bool
  trace_iff (u : I → Bool) (t : Fin k → Bool) :
    t = trace u ↔ ∀ i, t i = op i (fun j => read u t (arg i j))
namespace WirePlan
def eval (P : WirePlan I J w k) (u : I → Bool) (j : J) : Bool :=
  read u (P.trace u) (P.out j)
private def fromIn (k : ℕ) : Bool ⊕ I → Ref I k := Sum.map id Sum.inl
private theorem read_fromIn (u : I → Bool) (t : Fin k → Bool) (a : Bool ⊕ I) :
    read u t (fromIn k a) = Sum.elim id u a := by cases a <;> rfl
private theorem blank (w k : ℕ) (outs : J → Bool ⊕ I) :
    ∃ P : WirePlan I J w k, ∀ u j, P.eval u j = Sum.elim id u (outs j) :=
  ⟨{ arg := fun _ _ => .inl false
     op := fun _ _ => false
     out := fun j => fromIn k (outs j)
     trace := fun _ _ => false
     trace_iff := fun _ _ => funext_iff }, fun _ _ => read_fromIn ..⟩
private def extend (b : Bool) (u : I → Bool) : Option I → Bool :=
  (·.elim b u)
private def shift : Ref (Option I) k → Ref I (k+1)
  | .inl b => .inl b
  | .inr (.inl none) => .inr (.inr 0)
  | .inr (.inl (some i)) => .inr (.inl i)
  | .inr (.inr g) => .inr (.inr g.succ)
private theorem read_shift (u : I → Bool) (t : Fin (k+1) → Bool) (a : Ref (Option I) k) :
    read u t (shift a) = read (extend (t 0) u) (Fin.tail t) a := by
  rcases a with (_|((_|_)|_)) <;> rfl
private theorem cons (A : Fin (max 4 w) → Bool ⊕ I)
    (f : (Fin (max 4 w) → Bool) → Bool)
    (P : WirePlan (Option I) J w k) :
    ∃ Q : WirePlan I J w (k+1), ∀ u,
      Q.eval u = P.eval (extend (f (fun i => Sum.elim id u (A i))) u) := by
  let b (u : I → Bool) := f (fun i => Sum.elim id u (A i))
  let v (u : I → Bool) := extend (b u) u
  let tr (u : I → Bool) : Fin (k+1) → Bool := Fin.cons (b u) (P.trace (v u))
  refine ⟨{ arg := Fin.cons (fun i => fromIn _ (A i)) (fun g i => shift (P.arg g i))
            op := Fin.cons f P.op
            out := fun j => shift (P.out j)
            trace := tr
            trace_iff := ?_ }, ?_⟩
  swap
  · intro u
    funext j
    change read u (tr u) (shift (P.out j)) = read (v u) (P.trace (v u)) (P.out j)
    simp [tr, read_shift, v]
  · intro u t
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, read_fromIn, read_shift]
    change t = tr u ↔ t 0 = b u ∧ ∀ i, Fin.tail t i = _
    rw [← P.trace_iff]
    constructor
    · rintro rfl
      simp [tr, v]
    · rintro ⟨h0,h⟩
      calc
        _ = Fin.cons (t 0) (Fin.tail t) := (Fin.cons_self_tail t).symm
        _ = _ := by rw [h,h0]
private theorem from_available {x : σ → I → Bool} {a : σ → Bool}
    (hs : S ⊆ Set.range (fun i s => x s i)) (ha : a ∈ available S) :
    ∃ r, ∀ s, Sum.elim id (x s) r = a s := by
  rcases ha with (ha|⟨b,rfl⟩)
  · obtain ⟨i,rfl⟩ := hs ha
    exact ⟨.inr i, fun _ => rfl⟩
  · exact ⟨.inl b, fun _ => rfl⟩
end WirePlan
open WirePlan in
theorem Makes.realize_from {D : Signals σ} (h : Makes w S k D)
    (x : σ → I → Bool) (hx : S ⊆ Set.range (fun i s => x s i))
    (y : σ → J → Bool) (hy : ∀ j, (y · j) ∈ D) :
    ∃ P : WirePlan I J w k, ∀ s, P.eval (x s) = y s := by
  induction h generalizing I with
  | @stop _ k _ hd =>
    choose r hr using fun j => from_available hx (hd (hy j))
    obtain ⟨P,hP⟩ := blank w k r
    exact ⟨P, fun s => funext (fun j => (hP _ j).trans (hr j s))⟩
  | @step S _ _ n hn A hA f _ ih =>
    let b (s : σ) := f (A · s)
    let v (s : σ) := WirePlan.extend (b s) (x s)
    have hv : insert b S ⊆ Set.range (fun i s => v s i) := by
      rintro a (rfl|ha)
      · exact ⟨none,rfl⟩
      · obtain ⟨i,rfl⟩ := hx ha
        exact ⟨some i,rfl⟩
    obtain ⟨P,hP⟩ := ih v hv hy
    choose r hr using fun i => from_available hx (hA i)
    let R : Fin (max 4 w) → Bool ⊕ I :=
      Function.extend (Fin.castLEEmb hn) r (fun _ => .inl false)
    let F (u : Fin (max 4 w) → Bool) := f (fun i => u (Fin.castLEEmb hn i))
    obtain ⟨Q,hQ⟩ := WirePlan.cons R F P
    refine ⟨Q, fun s => ?_⟩
    have hb : F (fun i => Sum.elim id (x s) (R i)) = b s :=
      congrArg f (funext (fun i => by
        dsimp only
        rw [show R (Fin.castLEEmb hn i) = r i from (Fin.castLEEmb hn).injective.extend_apply ..]
        exact hr i s))
    rw [hQ, hb]
    exact hP s
theorem Makes.realize {y : (I → Bool) → J → Bool}
    (h : Makes w (coords I) k (Set.range (fun j u => y u j))) :
    ∃ P : WirePlan I J w k, P.eval = y := by
  obtain ⟨P,hP⟩ := h.realize_from id Set.Subset.rfl y (fun j => ⟨j,rfl⟩)
  exact ⟨P, funext hP⟩
namespace Codec.Fast
theorem realize {c : Codec α} (h : c.Fast w k)
    (y : α → J → Bool) (hy : Makes w c.src l (Set.range (fun j a => y a j)))
    (hm : k+l ≤ m) :
    ∃ P : WirePlan c.idx (Option J) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = y a j := by
  obtain ⟨D,hD,hsub⟩ := hy.extend (coords_pull_val c).symm.subset
  choose v hv he using fun j => hsub (Set.mem_range_self j)
  let z (u : c.idx → Bool) : Option J → Bool :=
    (·.elim (decide (u ∈ Set.range c.val)) (fun j => v j u))
  have hz : Makes w (coords c.idx) m (Set.range (fun j u => z u j)) := by
    apply ((Makes.union h.test.bit hD).mono hm).sub
    rintro _ ⟨(_|j),rfl⟩
    · left; exact Set.mem_singleton _
    · exact .inr (hv _)
  obtain ⟨P,hP⟩ := hz.realize
  refine ⟨P, ?_⟩
  rw [hP]
  exact ⟨by simp [z], fun a j => congrFun (he j) a⟩
theorem realize_easy {c : Codec α} (h : c.Fast w k)
    {d : Codec β} {y : α → β} (hy : d.Easy w c.src l y)
    (hm : k+d.len*l ≤ m) :
    ∃ P : WirePlan c.idx (Option d.idx) w m,
      (∀ u, P.eval u none = true ↔ u ∈ Set.range c.val) ∧
      ∀ a j, P.eval (c.val a) (some j) = d.val (y a) j :=
  h.realize (fun a => d.val (y a)) hy.make hm
end Codec.Fast
variable {b n : ℕ}
structure RealizationLoom {α : Type} {b : ℕ} (lab : α → Fin b → Bool)
    (wt : α → ℤ) (n m : ℕ) where
  le : b ≤ m+1
  Word : Type
  [finite : Finite Word]
  ok : Fin (n+1) → Fin (m+1) → Bool → Word → Prop
  bit : Word → Bool
  score : Word → ℤ
  small : ∀ v, (score v).natAbs ≤ 1
  row : α → Fin (n+1) → Bool
  col : α → Fin (m+1) → Word
  inj : Function.Injective row
  valid : ∀ a i j, ok i j (row a i) (col a j)
  onto : ∀ u v, (∀ i j, ok i j (u i) (v j)) → ∃ a, row a = u ∧ col a = v
  score_col : ∀ a j, score (col a j) = wt a
  bit_col : ∀ a j, bit (col a (Fin.castLE le j)) = lab a j
noncomputable instance _inst_rloom_fin {α : Type} {b : ℕ} {lab : α → Fin b → Bool} {wt : α → ℤ} {n m : ℕ} (L : RealizationLoom lab wt n m) : Finite L.Word := L.finite
namespace WirePlan
private abbrev Slot (w : ℕ) :=
  Option (Fin 2 ⊕ Unit ⊕ Unit ⊕ Fin (max 4 w))
private abbrev Word (w : ℕ) := Slot w → Bool
variable (P : WirePlan I (Option (Fin 2 ⊕ Fin b)) w (m+1))
private abbrev smallQ (i : Fin 2) : Slot w := some (.inl i)
private abbrev bitQ : Slot w := some (.inr (.inl ()))
private abbrev rowQ : Slot w := some (.inr (.inr (.inl ())))
private abbrev argQ (i : Fin (max 4 w)) : Slot w := some (.inr (.inr (.inr i)))
private def query (j : Fin (m+1)) : Slot w → Ref I (m+1)
  | none => P.out none
  | some (.inl i) => P.out (some (.inl i))
  | some (.inr (.inl _)) =>
      if h : j.val < b then P.out (some (.inr ⟨j,h⟩)) else .inl false
  | some (.inr (.inr (.inl _))) => .inr (.inr j)
  | some (.inr (.inr (.inr k))) => P.arg j k
private def rows (u : I → Bool) : Ref I (m+1) → Bool := read u (P.trace u)
private def cols (u : I → Bool) (j : Fin (m+1)) : Word w :=
  fun s => rows P u (query P j s)
private def ok (i : Ref I (m+1)) (j : Fin (m+1)) (h : Bool) (v : Word w) : Prop :=
  (∀ d, i = .inl d → h = d) ∧
  (∀ s, i = query P j s → h = v s) ∧
  v none = true ∧ v rowQ = P.op j (v <| argQ ·)
private theorem valid (u : I → Bool) (hu : P.eval u none = true) (i j) :
    ok P i j (rows P u i) (cols P u j) :=
  ⟨by rintro _ rfl; rfl, by rintro _ rfl; rfl, hu, ((P.trace_iff u _).mp rfl) j⟩
private theorem onto (r v) (h : ∀ i j, ok P i j (r i) (v j)) :
    ∃ u, P.eval u none = true ∧ rows P u = r ∧ cols P u = v := by
  let u (i : I) := r (.inr (.inl i))
  let t (j : Fin (m+1)) := r (.inr (.inr j))
  have hr : read u t = r := by
    funext i
    rcases i with (d|(_|_))
    · exact ((h (.inl d) 0).1 d rfl).symm
    · rfl
    · rfl
  have hv (j s) : read u t (query P j s) = v j s := by
    rw [hr]
    exact (h _ j).2.1 s rfl
  have ht : t = P.trace u := by
    apply (P.trace_iff _ _).mpr
    intro j
    exact (hv j rowQ).trans ((h (.inl false) j).2.2.2.trans
      (congrArg _ (funext (fun i => (hv j (argQ i)).symm))))
  rw [ht] at hr hv
  exact ⟨u,(hv 0 none).trans (h (.inl false) 0).2.2.1,hr,funext (fun j => funext (hv j))⟩
private theorem rows_inj : Function.Injective (rows P) :=
  fun _ _ h => funext (fun i => congrFun h (.inr (.inl i)))
private def score (v : Word w) : ℤ :=
  if v (smallQ 1) then -1 else if v (smallQ 0) then 1 else 0
private theorem small (v : Word w) : (score v).natAbs ≤ 1 := by
  unfold score
  split
  · decide
  split <;> decide
private theorem score_of (v : Word w) (z : ℤ) (hz : z.natAbs ≤ 1)
    (hv : ∀ i : Fin 2, v (smallQ i) = z.testBit i.val) :
    score v = z := by
  rw [score, hv, hv]
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with (rfl|rfl|rfl) <;> decide
private theorem score_cols (u : I → Bool) (z : ℤ) (hz : z.natAbs ≤ 1)
    (h : ∀ i : Fin 2, P.eval u (some (.inl i)) = z.testBit i.val) (j) :
    score (cols P u j) = z :=
  score_of _ _ hz h
private theorem bit_cols (u : I → Bool) (hb : b ≤ m+1) (j : Fin b) :
    cols P u (Fin.castLE hb j) bitQ = P.eval u (some (.inr j)) := by
  rw [cols]
  simp [query, j.isLt]
  rfl
private theorem card_word (w : ℕ) :
    Nat.card (Word w) ≤ 2^(max 4 w + 5) := by
  simp [Word, Slot, Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end WirePlan
open WirePlan in
theorem Codec.Fast.loom {c : Codec α} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, (wt a).natAbs ≤ 1)
    (hb : b ≤ m+1) (hm : k + (2+b)*k ≤ m+1) :
    ∃ L : RealizationLoom lab wt (2+c.len+m) m,
      Nat.card L.Word ≤ 2^(max 4 w + 5) := by
  let y (a : α) : Fin 2 ⊕ Fin b → Bool :=
    Sum.elim (fun i => (wt a).testBit i) (lab a)
  have hy (j) : Bit w c.src k (y · j) := by
    cases j with
    | inl i => exact hw i
    | inr i => exact hl i
  obtain ⟨P,hP,hout⟩ := h.realize y (Makes.range hy)
    (m:=m+1) (by simpa [Nat.card_sum] using hm)
  let e : Fin (2+c.len+m+1) ≃ Ref c.idx (m+1) :=
    (Finite.equivFinOfCardEq (by simp [Ref, Nat.card_sum, len, add_assoc])).symm
  refine ⟨{
    le := hb
    Word := Word w
    ok := fun i => ok P (e i)
    bit := (· bitQ)
    score := score
    small := small
    row := fun a i => rows P (c.val a) (e i)
    col := fun a => cols P (c.val a)
    inj := ?_
    valid := fun a i j => valid P _ ((hP _).mpr ⟨a,rfl⟩) _ j
    onto := ?_
    score_col := fun a => score_cols P _ _ (hs a) (fun i => hout a (.inl i))
    bit_col := fun a j => (bit_cols P _ hb j).trans (hout a (.inr j))
  }, card_word _⟩
  · intro a b he
    apply c.inj
    apply rows_inj P
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact congrFun he i
  · intro r v hv
    obtain ⟨u,hu,hr,hc⟩ := onto P (r ∘ e.symm) v (by
      intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      simpa using hv i j)
    obtain ⟨a,rfl⟩ := (hP _).mp hu
    exact ⟨a, by simp [hr], hc⟩
end OAT.Tensor.Diagonal
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLRealize

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid
noncomputable section
noncomputable section
namespace OAT.Tensor.Diagonal
open scoped Classical
namespace LoomGrid
variable {n m b : ℕ}
abbrev V (n m : ℕ) := Fin (n+1) × Fin (m+1)
def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j
@[simp] theorem turn_up_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((0,j),0) = ((0,j),0) := by simp [turn]
@[simp] theorem turn_up (i : Fin n) (j : Fin (m+1)) :
    turn ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [turn]
@[simp] theorem turn_right_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [turn]
@[simp] theorem turn_right (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [turn]
@[simp] theorem turn_down_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [turn]
@[simp] theorem turn_down (i : Fin n) (j : Fin (m+1)) :
    turn ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [turn]
@[simp] theorem turn_left_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,0),3) = ((i,0),3) := by simp [turn]
@[simp] theorem turn_left (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [turn]
def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp
@[simp] theorem flip : (grid n m).flip = turn := rfl
theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => exact Relation.ReflTransGen.refl
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')
section
open Map
theorem cell_glue (u r d l : Map.Plane) (closed : u + r + d + l = 0)
    (X : List Map.Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]
theorem row_sweep (u r d l : Fin (m+1) → Map.Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs
theorem area_prefix {t : ℕ} (f : Fin t → Map.Plane) (hb : b ≤ t)
    (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    rintro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h _ (Nat.le_add_right ..)
  rw [List.ofFn_add, he, area_append]
  simp
def start (hb : b ≤ m+1) (k : Fin b) : V n m :=
  (0, Fin.castLE hb k)
theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt
end
def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none
theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]
theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb
variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)
abbrev State (v : V n m) :=
  {q : Bool × L.Word // L.ok v.1 v.2 q.1 q.2}
def name {X : Type} [Finite X] (x : X) : ℕ := Finite.equivFin X x
theorem name_lt {X : Type} [Finite X] (x : X) : name x < Nat.card X :=
  (Finite.equivFin X x).isLt
theorem name_inj {X : Type} [Finite X] : Function.Injective (name (X:=X)) :=
  Fin.val_injective.comp (Finite.equivFin X).injective
def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1
def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1
def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2
def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩
theorem run_inj : Function.Injective (run L) := by
  intro a b h
  apply L.inj
  funext i
  exact congrArg (fun s => s.val.1) (congrFun h (i,0))
def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)
theorem valid_run (a : α) : valid L (run L a) := by
  rintro ⟨⟨i,j⟩,p⟩
  rw [flip]
  fin_cases p
  · cases i using Fin.cases <;> simp only [Fin.reduceFinMk, turn_up, turn_up_end] <;> rfl
  · cases j using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_right, turn_right_end] <;> rfl
  · cases i using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_down, turn_down_end] <;> rfl
  · cases j using Fin.cases <;> simp only [Fin.reduceFinMk, turn_left, turn_left_end] <;> rfl
theorem range_of_valid {u : ∀ v, State L v} (h : valid L u) :
    u ∈ Set.range (run L) := by
  let x i := (u (i,0)).val.1
  let y j := (u (0,j)).val.2
  have hx (i j) : (u (i,j)).val.1 = x i := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i,j.castSucc),1)
      rw [flip, turn_right] at he
      exact congrArg Prod.fst he
  have hy (i j) : (u (i,j)).val.2 = y j := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i.castSucc,j),2)
      rw [flip, turn_down] at he
      exact congrArg Prod.fst he
  obtain ⟨a,hx',hy'⟩ := L.onto x y (by
    intro i j
    rw [← hx i j, ← hy i j]
    exact (u (i,j)).property)
  exact ⟨a, funext (fun (i,j) => Subtype.ext (Prod.ext
    ((congrFun hx' i).trans (hx i j).symm)
    ((congrFun hy' j).trans (hy i j).symm)))⟩
theorem term_run (x : Fin b → Bool) (a : α) :
    (∀ v k, (slab L).terminal v = some k → (slab L).bit v (run L a v) = x k)
    ↔ lab a = x := by
  change (∀ v : V n m, ∀ k, terminal b v = some k → L.bit (L.col a v.2) = x k) ↔ _
  simp_rw [terminal_iff L.le]
  exact ⟨fun h => funext (fun k => (L.bit_col a k).symm.trans (h _ k rfl)),
    by rintro rfl v k rfl; exact L.bit_col a k⟩
theorem weight_run (a : α) :
    ∏ᶠ v, ((slab L).rule v).wt (run L a v) = wt a := by
  change ∏ᶠ v : V n m, (if v = (0,0) then L.score (L.col a v.2) else 1) = _
  rw [finprod_eq_single _ (0,0) (fun _ hv => ite_eq_right hv), ite_eq_left rfl]
  exact L.score_col a _
theorem push_sum {X Y : Type} {f : X → ℤ} {g : Y → ℤ}
    {e : Y → X} (he : Function.Injective e)
    (hz : ∀ x, x ∉ Set.range e → f x = 0)
    (hv : ∀ y, f (e y) = g y) :
    ∑ᶠ x, f x = ∑ᶠ y, g y := by
  rw [← funext hv, ← finsum_mem_range he, finsum_mem_def]
  refine finsum_congr (fun x => ?_)
  by_cases h : x ∈ Set.range e <;> simp [h, hz]
theorem value (x : Fin b → Bool) :
    (slab L).value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  rw [Slab.value]
  apply push_sum (run_inj L)
  · exact fun u hu => ite_eq_right (fun h => hu (range_of_valid L h.1))
  · intro a
    rw [term_run L x a, weight_run L a]
    simp only [show (slab L).G.Match (LocalRule.messages (slab L).rule (run L a)) from valid_run L a,
      true_and]
theorem small {w : ℕ} (h : Nat.card L.Word ≤ 2^w) :
    (slab L).Small ((n+1)*(m+1)) (w+1) where
  size := by
    change Nat.card (V n m) ≤ _
    simp [V]
  small (v : V n m) := by
    have hl (s : State L v) (p : Port) : label L s p < 2^(w+1) := by
      unfold label
      split
      · exact (name_lt _).trans_le (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact (name_lt _).trans_le (by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ w+1 by omega)
          simpa [Nat.card_eq_fintype_card] using this)
    refine ⟨?_, hl, hl, ?_⟩
    · calc
        Nat.card (State L v) ≤ Nat.card (Bool × L.Word) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = 2 * Nat.card L.Word := by rw [Nat.card_prod]; simp [Nat.card_eq_fintype_card]
        _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ h
    · intro (s : State L v)
      change |if v = (0,0) then L.score s.val.2 else 1| ≤ 1
      split
      · have := L.small s.val.2
        rw [abs_le]
        omega
      · simp
end LoomGrid
open LoomGrid in
theorem Codec.Fast.slab {α : Type} {c : Codec α} {w k b : ℕ} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, |wt a| ≤ 1) :
    ∃ s : Slab b, s.Small ((b+k+6)^4) (w+10) ∧
      ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  have hs' (a) : (wt a).natAbs ≤ 1 := by
    have := abs_le.mp (hs a)
    omega
  let m := (2+b+1)*(k+1)
  have hb : b ≤ m+1 := by unfold m; rw [Nat.mul_succ]; omega
  have hm : k + (2+b)*k ≤ m+1 := by unfold m; rw [Nat.mul_succ, Nat.succ_mul (2+b)]; omega
  obtain ⟨L,hL⟩ := h.loom hl hw hs' hb hm
  refine ⟨_, (small L hL).mono ?_ (by omega), value L⟩
  have hn : 2+c.len+m+1 ≤ (b+k+6)^2 :=
    calc
      _ ≤ (2+b+2)*(k+2) := by
        have := h.len_le
        unfold m
        rw [Nat.mul_succ _ (k+1), Nat.succ_mul (2+b+1)]
        omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  rw [show 4 = 2+2 from rfl, pow_add]
  exact Nat.mul_le_mul hn (by omega)
end OAT.Tensor.Diagonal
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
noncomputable section
noncomputable section
namespace OAT.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
namespace PhaseA
open Classical
variable {s : Scale}
abbrev p := (10:ℕ)^1300
abbrev z := peak + 10^10
theorem arity_pos (s : Scale) : 0 < s.arity :=
  (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
theorem arity_bound (s : Scale) : s.arity ≤ s.B z := by
  exact (Nat.le_trans (BoundCore.R_add s true s.headerLen (s.L * s.n) { n := 0, b := ((1 * ((10 ^ 200) ^ 5)) + 1000000), t := 0, c := 1 } 1 1 (BoundCore.R_trans true s.headerLen (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 4 }) (BoundCore.v s { n := 0, b := ((1 * ((10 ^ 200) ^ 5)) + 1000000), t := 0, c := 1 }) (BoundCore.R_trans true s.headerCodec.len (3 * s.L + 2) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 4 }) (Scale.header_len s) (BoundCore.R_add s true (3 * s.L) 2 { n := 0, b := 1000000, t := 0, c := 3 } 3 1 (BoundCore.R_mul s true 3 s.L { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 1000000, t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 4 } { n := 0, b := ((1 * ((10 ^ 200) ^ 5)) + 1000000), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true s.L s.n { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_of_eq true (s.B peak) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.eq_B s BoundCore.peak_eq')))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((1 * ((10 ^ 200) ^ 5)) + 1000000), t := 0, c := 2 } { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B z) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_add (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)) BoundCore.peak_eq' (Eq.refl (10 ^ 10)) (by norm_num))))))
theorem total (s : Scale) : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    show Fintype.card s.pid = s.N by simp [Scale.pid, Scale.N]]
  exact Nat.mul_le_mul_left _ (arity_bound s)
theorem calls (s : Scale) : Fintype.card s.Call ≤ 2^(s.N * s.B z) := by
  have h : Fintype.card s.Wiring ≤ Fintype.card (s.pid → s.Cables) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  simp only [Scale.pid, Scale.Cables, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  change (s.D+1)*(((2^s.n)^s.L)^s.N) ≤ _
  exact (Nat.le_trans (BoundCore.L_mul s true (s.D + 1) (((2 ^ s.n) ^ s.L) ^ s.N) { n := 1, b := ((1 * ((10 ^ 200) ^ 5)) + 1000000), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (s.D + 1) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 })) (Nat.pow 2 (BoundCore.v s { n := 1, b := ((1 * ((10 ^ 200) ^ 5)) + 1000000), t := 0, c := 1 })) (BoundCore.R_trans true (s.D + 1) (Nat.pow 2 ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 })) (BoundCore.L_add s.D 1 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (BoundCore.L_lit_hi s 1 0 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := 1000000, t := 0, c := 2 } (Eq.refl true)))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }).add 1) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 3 }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) 1 { n := 0, b := 1000000, t := 0, c := 2 } 2 1 (Nat.le_refl (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 3 } { n := 1, b := ((1 * ((10 ^ 200) ^ 5)) + 1000000), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_pow s true ((2 ^ s.n) ^ s.L) s.N { n := 0, b := ((1 * ((10 ^ 200) ^ 5)) + 1000000), t := 0, c := 1 } { n := 1, b := 0, t := 0, c := 1 } (BoundCore.L_pow s true (2 ^ s.n) s.L { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } { n := 0, b := 1000000, t := 0, c := 1 } (BoundCore.L_pow s true 2 s.n { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B peak) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.eq_B s BoundCore.peak_eq'))) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000))) (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 1, b := ((1 * ((10 ^ 200) ^ 5)) + 1000000), t := 0, c := 2 } { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.N * s.B z) { n := 0, b := 0, t := 0, c := 1 } { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_mul s false s.N (s.B z) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B z) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_add (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)) BoundCore.peak_eq' (Eq.refl (10 ^ 10)) (by norm_num))))))))
abbrev Comp (slab : Slab s.arity) :=
  Grammar.Compression s z 100 (fun _ : Unit => slab)
variable {slab : Slab s.arity} (c : Comp slab)
abbrev bus : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.costGate
theorem small : (bus c).Small where
  dim := c.dim
  rows := (c.tiny _).records
  charge := (c.tiny _).charge
  slope := c.slope
  limit := c.limit
theorem bounded : (bus c).Bounded := by
  intro x t ht
  obtain ⟨size,lo,hi⟩ :=
    c.bounds _ (total s) _ _ (s.shift_nonpos t.1.1) t.2 ht
  exact ⟨size.trans (by exact (Nat.le_trans (BoundCore.R_mul s true (s.N * s.B z) (s.B 1) { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (BoundCore.R_mul s true s.N (s.B z) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B z) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_add (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)) BoundCore.peak_eq' (Eq.refl (10 ^ 10)) (by norm_num))))) (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := ((1 * ((10 ^ 200) ^ 5)) + 10000000001), t := 0, c := 1 } { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_mul s false s.N (s.B (peak + 10 ^ 20)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B (peak + 10 ^ 20)) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_add (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)) BoundCore.peak_eq' (Eq.refl (10 ^ 20)) (by norm_num)))))))), lo, hi⟩
def Works (slab : Slab s.arity) (F : Host s) : Prop :=
  ∀ u, slab.value (s.ask u) = F.run u
theorem sum_host {F : Host s} (h : Works slab F) (x : s.Input) :
    F.val x = ∑ a : s.Call, cash (s.shift a.1) *
      ((∏ p, slab.value (s.query x a p) : ℤ) : ℝ) := by
  unfold Works at h
  rw [Fintype.sum_prod_type]
  simp only [Host.val, Host.pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
    Scale.query, h]
  rfl
theorem near [SparseGenus] {F : Host s} (h : Works slab F) (x : s.Input) :
    Near (1/4) (F.val x) ((bus c).loom.val x) := by
  rw [sum_host h x, (bus c).loom_val (bounded c) (bus c).correct,
    show (1/4 : ℝ) = err 2 by norm_num [err]]
  exact Near.sum_budget
    (fun a _ => c.near _ (total s) (s.query x a) _ (s.shift_nonpos a.1))
    (by rw [Finset.card_univ]; exact calls s)
    (by exact (Nat.le_trans (BoundCore.R_add s true (s.N * s.B z) 2 { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } 1 1 (BoundCore.R_mul s true s.N (s.B z) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B z) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_add (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)) BoundCore.peak_eq' (Eq.refl (10 ^ 10)) (by norm_num))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 2 } { n := 1, b := ((1 * ((10 ^ 200) ^ 5)) + 10000000001), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_mul s false (s.N * s.B z) (s.B 1) { n := 1, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (BoundCore.R_mul s false s.N (s.B z) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B z) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_add (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)) BoundCore.peak_eq' (Eq.refl (10 ^ 10)) (by norm_num))))) (BoundCore.R_of_eq false (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))))))
theorem ask_easy (w k : ℕ) :
    (Codec.word (Fin s.arity)).Easy w s.invocCodec.src k s.ask := by
  have hr : s.invocCodec.Easy w s.invocCodec.src k id := .id _
  intro t
  change Bit _ _ _ (fun u => s.ask u t)
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · simp_rw [s.ask_early]
    exact hr.fst _
  · simp_rw [s.ask_cable]
    exact hr.snd.apply i j
theorem ask_sum (F : Host s) (u : s.Invoc) :
    (∑ v : s.Invoc, if s.ask v = s.ask u then F.run v else 0) = F.run u := by
  simp [s.ask_inj.eq_iff]
theorem host_slab {F : Host s} (h : F.Fast) :
    ∃ a : Slab s.arity, a.Small (s.B p) (s.B 100) ∧ Works a F := by
  obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (peak + 10 ^ 9)) (BoundCore.v s { n := 0, b := ((1 * ((10 ^ 200) ^ 5)) + 1000000000), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_add ((1 * ((10 ^ 200) ^ 5)) + 1000000000) BoundCore.peak_eq' (Eq.refl (10 ^ 9)) (by norm_num)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((1 * ((10 ^ 200) ^ 5)) + 1000000000), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 6), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 1200)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 6), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 1200 200 6 0 ((10 ^ 200) ^ 6) (Eq.refl true) (by norm_num)))))))).slab
    (ask_easy _ _) h.digits (fun _ => h.bound ..)
  refine ⟨a, hs.mono (by exact (Nat.le_trans (BoundCore.R_pow s true (s.arity + s.B (10 ^ 1200) + 6) 4 { n := 0, b := ((10 ^ 200) ^ 6), t := 0, c := 3 } (BoundCore.R_add s true (s.arity + s.B (10 ^ 1200)) 6 { n := 0, b := ((10 ^ 200) ^ 6), t := 0, c := 2 } 2 1 (BoundCore.R_add s true s.arity (s.B (10 ^ 1200)) { n := 0, b := ((10 ^ 200) ^ 6), t := 0, c := 1 } 1 1 (BoundCore.R_trans true s.arity (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 6), t := 0, c := 1 }) (BoundCore.R_trans true s.arity (s.B z) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 }) (arity_bound s) (BoundCore.R_of_eq true (s.B z) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_add (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)) BoundCore.peak_eq' (Eq.refl (10 ^ 10)) (by norm_num))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 190))) + 1) * (10 ^ 10)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 6), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 1200)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 6), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 1200 200 6 0 ((10 ^ 200) ^ 6) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 6), t := 0, c := 1 }) (BoundCore.R_of_eq true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v_lit s 6)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 6 } { n := 0, b := ((10 ^ 200) ^ 6), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (4 * ((10 ^ 200) ^ 6)), t := 0, c := 81 } { n := 0, b := (((10 ^ 200) ^ 6) * (10 ^ 100)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B p) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 6) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 1300 200 6 100 (((10 ^ 200) ^ 6) * (10 ^ 100)) (Eq.refl true) (by norm_num))))))) (by exact (Nat.le_trans (BoundCore.R_add s true (s.B 50) 10 { n := 0, b := 50, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 50) (BoundCore.v s { n := 0, b := 50, t := 0, c := 1 }) (BoundCore.v_B s 50)) (BoundCore.R_trans true 10 (BoundCore.v s { n := 0, b := 0, t := 0, c := 10 }) (BoundCore.v s { n := 0, b := 50, t := 0, c := 1 }) (BoundCore.R_of_eq true 10 (BoundCore.v s { n := 0, b := 0, t := 0, c := 10 }) (BoundCore.v_lit s 10)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 10 } { n := 0, b := 50, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 50, t := 0, c := 2 } { n := 0, b := 100, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 100) (BoundCore.v s { n := 0, b := 100, t := 0, c := 1 }) (BoundCore.v_B s 100))))), fun u => ?_⟩
  rw [hv, finsum_eq_sum_of_fintype]
  exact ask_sum F u
theorem final [SparseGenus] [HasMeso] : CompressionImpliesPhaseA := by
  intro compress
  obtain ⟨T,h⟩ := compress p z 100 le_rfl
  use T
  intro s hs F hf
  obtain ⟨a,small_a,ha⟩ := host_slab hf
  obtain ⟨c⟩ : Nonempty (Comp a) :=
    h s hs _ (fun _ => arity_pos s) (fun _ => small_a)
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup ((small c).fast) ((bus c).regular (bus c).correct)
  exact ⟨A,sa,fa,fun x => by rw [v]; exact near c ha x⟩
end PhaseA
theorem CompressionImpliesPhaseA.stepFlavor [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := PhaseA.final
end OAT.Tensor.Diagonal
namespace OAT.Tensor.Diagonal
theorem CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := CompressionImpliesPhaseA.stepFlavor
end OAT.Tensor.Diagonal
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
namespace Sparse
variable {C : Type} {n b : ℕ}
def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val
variable [LinearOrder C]
def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)
namespace Sorted
variable {f : Fin n → C × Signed b}
theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · exact fun j _ hji => ite_eq_right fun e => hji (h e.symm)
private def index (hf : Sorted f) (q : C → ℤ) (hq : summary f = q) :
    Fin n ≃o {a // q a ≠ 0} := by
  let g (i : Fin n) : {a // q a ≠ 0} :=
    ⟨(f i).1, by rw [← hq, hf.read]; exact hf.1 i⟩
  have hg : StrictMono g := fun _ _ h => hf.2 h
  exact hg.orderIsoOfSurjective _ (by
    intro a; by_contra hn
    apply a.property
    rw [← congrFun hq a.val]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hn ⟨i, Subtype.ext e.symm⟩)
theorem load_eq (hf : Sorted f) : load (summary f) = n :=
  (Nat.card_congr (hf.index _ rfl).symm.toEquiv).trans (Nat.card_fin _)
theorem unique {g : Fin n → C × Signed b} (hf : Sorted f) (hg : Sorted g)
    (he : summary f = summary g) : f = g := by
  have : hf.index _ he = hg.index _ rfl := Subsingleton.elim _ _
  funext i
  have e : (f i).1 = (g i).1 := congrArg (fun e => (e i).val) this
  refine Prod.ext e (Subtype.ext ?_)
  rw [← hf.read, ← hg.read, he, e]
end Sorted
theorem exists_sorted [Finite C] (q : C → ℤ) (hn : load q = n)
    (hq : ∀ a, (q a).natAbs ≤ 2^b) :
    ∃ f : Fin n → C × Signed b, Sorted f ∧ summary f = q := by
  let := Fintype.ofFinite C
  let e : Fin n ≃o {a // q a ≠ 0} :=
    Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans hn)
  let f (i : Fin n) := ((e i).val, (⟨q (e i), hq _⟩ : Signed b))
  have hf : Sorted f := ⟨fun i => (e i).property, fun _ _ h => e.strictMono h⟩
  refine ⟨f, hf, ?_⟩
  funext a
  by_cases ha : q a ≠ 0
  · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    have : (e i).val = a := congrArg Subtype.val hi
    rw [← this]
    exact hf.read i
  · rw [not_ne_iff.mp ha]
    simp only [summary, Finset.sum_apply, postAt_apply]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun (he : a = (e i).val) =>
      ha (he.symm ▸ (e i).property)
end Sparse
variable (s : Scale)
abbrev width := s.B 1000
abbrev fuel := s.B (10^200)
structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)
abbrev block := s.B (10^950)
abbrev packetLimit := s.B (10^960)
abbrev amountFuel := s.B (10^220)
def quota := 3 * (s.N * s.B (peak-gap))
abbrev Index := Fin (packetLimit s)
abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)
abbrev Extra := Option Bool
def extra (c e ne : ℤ) : Extra → ℤ
  | none => c
  | some true => e
  | some false => ne
def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0
theorem sum_once {C : Type} (v : C → ℤ) (c : C) :
    ∑ p, once s v p c = v c := by
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · simp [once]
  · intro p _ hp
    simp [once, hp]
namespace Starter
variable {s} (A : Starter s)
abbrev Public := A.Coord ⊕ Extra
def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))
def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)
def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)
def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)
def hot : A.Public := .inr (some true)
def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat
abbrev publicSum := Jobs.total A.publicRow
theorem publicSum_eq (m : Multiset A.Row) :
    A.publicSum m =
    Sum.elim (A.charges m) (extra m.card (A.exponent m) (- A.exponent m)) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [map_zero]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;> simp [Soup.charges, extra, Soup.exponent]
  | cons r m ih =>
    have : A.publicSum (r ::ₘ m) = A.publicRow r + A.publicSum m := by
      simp [publicSum, jobs_total_apply]
    rw [this, ih]
    funext a
    rcases a with (_ | (_ | (_ | _))) <;>
      simp [publicRow, Soup.charges, extra, Soup.exponent, add_comm]
theorem admits_iff (x : s.Input) (q : A.Public → ℤ) :
    A.Admits x q ↔
      (∀ c, q (.inl c) + ∑ p, A.extCharge p (x p) c ≤ (A.threshold c).toNat) ∧
      q (.inr none) ≤ A.cap ∧
      q (.inr (some false)) ≤ s.D ∧
      q A.hot ≤ 0 := by
  simp [Admits, Sum.forall, Option.forall, Bool.forall_bool, publicExt,
    sum_once, offsets, extra, publicThreshold, hot]
theorem valid_iff (x : s.Input) (m : Multiset A.Row) :
    A.Valid x m ↔ A.Admits x (A.publicSum m) := by
  rw [admits_iff, publicSum_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, extra, hot, Int.ofNat_le,
    show -(A.exponent m) ≤ s.D ↔ -(s.D : ℤ) ≤ A.exponent m from by omega]
  exact ⟨fun h => ⟨h.charges, h.size, h.lo, h.hi⟩, fun ⟨c, s, l, h⟩ => ⟨s, l, h, c⟩⟩
theorem load_publicSum (m : Multiset A.Row) :
    load (A.publicSum m) ≤ load (A.charges m) + 3 := by
  rw [publicSum_eq, load_sum_elim]
  exact Nat.add_le_add_left ((load_le_card _).trans (by simp [Extra])) _
theorem public_bounds (m : Multiset A.Row) (hne : m ≠ 0) (hm : m.card ≤ block s) :
    0 < load (A.publicSum m) ∧
    load (A.publicSum m) ≤ packetLimit s ∧
    ∀ a, (A.publicSum m a).natAbs ≤ 2 ^ amountFuel s := by
  refine ⟨(load_pos_iff _).mpr ⟨.inr none, ?_⟩, (A.load_publicSum m).trans ?_, ?_⟩
  · simp [publicSum_eq, extra, hne]
  · exact (Nat.le_trans (BoundCore.R_add s true (load (A.charges m)) 3 { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (load (A.charges m)) (m.card * fuel s) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 1 }) (Soup.FastData.load_charges A.data m) (BoundCore.R_mul s true m.card (fuel s) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.R_trans true m.card (block s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 }) hm (BoundCore.R_of_eq true (s.B (10 ^ 950)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num))))) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 960)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 960 200 4 160 (((10 ^ 200) ^ 4) * (10 ^ 160)) (Eq.refl true) (by norm_num))))))
  · rw [publicSum_eq]
    have h : (A.exponent m).natAbs ≤ 2 ^ amountFuel s := by
      exact (Nat.le_trans (BoundCore.R_trans true (A.exponent m).natAbs (m.card * 2 ^ fuel s) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 2 })) (Soup.FastData.exponent_bound A.data m) (BoundCore.L_mul s true m.card (2 ^ fuel s) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true m.card (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) })) hm (BoundCore.R_of_eq true (s.B (10 ^ 950)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) })) (BoundCore.eq_L_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_pow s true 2 (fuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (amountFuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 220)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 220 200 1 20 ((10 ^ 200) * (10 ^ 20)) (Eq.refl true) (by norm_num)))))))
    rintro (a | (_ | (_ | _))) <;> simp only [Sum.elim_inl, Sum.elim_inr, extra]
    · exact (Nat.le_trans (BoundCore.R_trans true (A.charges m a).natAbs (m.card * (fuel s * 2 ^ fuel s)) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 3 })) (Soup.FastData.charges_bound A.data m a) (BoundCore.L_mul s true m.card (fuel s * 2 ^ fuel s) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 2 (BoundCore.R_trans true m.card (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) })) hm (BoundCore.R_of_eq true (s.B (10 ^ 950)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) })) (BoundCore.eq_L_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_mul s true (fuel s) (2 ^ fuel s) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (fuel s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 200) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (10 ^ 200) })) (BoundCore.L_B s (10 ^ 200))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (10 ^ 200) } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_pow s true 2 (fuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (amountFuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 220)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 220 200 1 20 ((10 ^ 200) * (10 ^ 20)) (Eq.refl true) (by norm_num)))))))
    · rw [Int.natAbs_natCast]; exact (Nat.le_trans (BoundCore.R_trans true m.card (block s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) })) hm (BoundCore.R_of_eq true (s.B (10 ^ 950)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) })) (BoundCore.eq_L_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 150)) } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (amountFuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 220)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 220 200 1 20 ((10 ^ 200) * (10 ^ 20)) (Eq.refl true) (by norm_num)))))))
    · simpa
    · exact h
theorem grouped_bound (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m) :
    ∑ᶠ k, load (A.publicSum (A.group m k)) ≤ quota s := by
  suffices (∑ᶠ k, load (A.publicSum (A.group m k))) ≤ 3 * A.sparsity m from
    this.trans (Nat.mul_le_mul_left _ (A.small.sparse x m h))
  let := Fintype.ofFinite A.Key
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i e; rw [e, map_zero, load_zero]; exact Nat.zero_le _
  · refine (A.load_publicSum _).trans ?_
    unfold load
    omega
abbrev Packet := A.Public × Signed (amountFuel s)
abbrev Job := Capsule A.Key A.Packet (packetLimit s)
abbrev Profile := Finset A.Job
def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
def temperature (p : A.Profile) := A.net p A.hot
structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)
theorem temperature_le {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    A.temperature p ≤ 0 :=
  ((A.admits_iff ..).mp h.admits).2.2.2
abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option
abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)
abbrev Vec := Fin (block s) → Option A.Row
def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets
def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v
def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k
def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j
abbrev State (j : A.Job) := {v // A.Pass j v}
def emit (j : A.Job) (v : A.State j) := contents v.val
theorem sorted_load {j : A.Job} (h : A.Sorted j) :
    load (A.summary j) = j.length :=
  letI := A.publicCodec.order
  Sparse.Sorted.load_eq h
theorem load_emit (j : A.Job) (v : A.State j) :
    load (A.publicSum (A.emit j v)) = j.length := by
  rw [emit, v.property.2.2.2]
  exact A.sorted_load v.property.1
theorem sorted_unique {i j : A.Job} (hi : A.Sorted i) (hj : A.Sorted j)
    (hk : i.key = j.key) (he : A.summary i = A.summary j) : i = j := by
  have hl : i.length = j.length := by rw [← A.sorted_load hi, he, A.sorted_load hj]
  have hn : i.index = j.index := Fin.ext (Nat.succ.inj hl)
  rcases i with ⟨_, _, _⟩
  rcases j with ⟨_, _, _⟩
  cases hk; cases hn
  let := A.publicCodec.order
  exact congrArg _ (Sparse.Sorted.unique hi hj he)
theorem emit_ne (j : A.Job) (v : A.State j) :
    A.emit j v ≠ 0 := by
  intro e
  have := A.load_emit j v
  rw [e, map_zero, load_zero] at this
  exact Nat.succ_ne_zero _ this.symm
theorem faithful : Jobs.Faithful Capsule.key A.key A.emit where
  tagged _ v := v.property.2.2.1
  ne := A.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (A.emit_ne i v)
    refine A.sorted_unique v.property.1 w.property.1
      ((v.property.2.2.1 _ hr).symm.trans (w.property.2.2.1 _ ?_)) ?_
    · rw [e] at hr; exact hr
    · rw [← v.property.2.2.2, ← w.property.2.2.2]
      exact congrArg _ e
  inj j v w e :=
    letI := A.data.row.option.order
    Subtype.ext (contents_inj v.property.2.1 w.property.2.1 e)
theorem localize (x : s.Input) (m : Multiset A.Row) (h : A.Valid x m)
    (k : A.Key) (hk : Jobs.fiber A.key m k ≠ 0) :
    ∃ j : A.Job, j.key = k ∧ ∃ v, A.emit j v = Jobs.fiber A.key m k := by
  let g := Jobs.fiber A.key m k
  have hg : g.card ≤ block s := A.small.group x m h k
  obtain ⟨h1, h2, h3⟩ := A.public_bounds g hk hg
  let n : Index s := ⟨load (A.publicSum g) - 1, by omega⟩
  let := A.publicCodec.order
  obtain ⟨f, hf, e⟩ := Sparse.exists_sorted _ (n := n.val+1)
    (Nat.sub_add_cancel h1).symm h3
  let := A.data.row.option.order
  obtain ⟨v, hv, ev⟩ := exists_contents_eq (I := Fin (block s)) g (by simpa)
  have hp : A.Pure k v := fun r hr => ((Jobs.mem_fiber A.key).mp (ev ▸ hr)).2
  let j : A.Job := ⟨k, n, f⟩
  exact ⟨j, rfl, ⟨v, hf, hv, hp, by rw [ev]; exact e.symm⟩, ev⟩
theorem public_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.publicSum (Jobs.aggregate A.emit p v) = A.net p := by
  rw [Jobs.aggregate, map_sum]
  exact Finset.sum_congr rfl fun j _ => (v j).property.2.2.2
theorem aggregate_valid (x : s.Input) (p : A.Profile)
    (hd : Jobs.Distinct Capsule.key p) (v : Jobs.Choices A.State p) :
    A.Valid x (Jobs.aggregate A.emit p v) ↔ A.Allowed x p := by
  let m := Jobs.aggregate A.emit p v
  have hm : A.Valid x m ↔ A.Admits x (A.net p) := by rw [valid_iff, A.public_aggregate]
  refine ⟨fun h => ⟨hd, ?_, hm.mp h⟩, fun h => hm.mpr h.admits⟩
  refine le_trans ?_ (A.grouped_bound x m h)
  let := Fintype.ofFinite A.Key
  rw [finsum_eq_sum_of_fintype]
  let e : p ↪ A.Key := ⟨fun j => j.val.key, hd⟩
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : A.group m (e j) = A.emit _ (v j) := A.faithful.read hd v j
  rw [this, A.load_emit]
def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)
theorem exponent_aggregate (p : A.Profile) (v : Jobs.Choices A.State p) :
    A.exponent (Jobs.aggregate A.emit p v) = A.temperature p := by
  rw [temperature, ← A.public_aggregate p v, publicSum_eq]
  rfl
theorem weights_sum (S : Soup s) {I : Type} [Fintype I] (f : I → Multiset S.Row) :
    S.weights (∑ i, f i) = ∏ i, S.weights (f i) := by
  let g : Multiset S.Row →+ Multiset ℤ :=
    { toFun := Multiset.map S.weight
      map_add' := by simp
      map_zero' := by simp }
  change (g _).prod = _
  rw [map_sum, Multiset.prod_sum]
  rfl
theorem val_eq (x : s.Input) :
    A.val x =
      ∑ᶠ p : {p // A.Allowed x p},
        cash (A.temperature p.val) * ((∏ j : p.val, A.factor j.val : ℤ) : ℝ) := by
  refine (A.faithful.tally_prod A.term (A.Valid x) (A.Allowed x)
    (fun p => cash (A.temperature p))
    (fun j v => (A.weights (A.emit j v) : ℝ))
    (A.localize x) (fun _ h => h.distinct) (A.aggregate_valid x) ?_).trans ?_
  · intro p v
    rw [Soup.term, exponent_aggregate, Jobs.aggregate, weights_sum, Int.cast_prod]
  · refine finsum_congr fun p => ?_
    rw [Int.cast_prod]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    let := Fintype.ofFinite (A.State j.val)
    simp [factor, finsum_eq_sum_of_fintype]
end Starter
abbrev tape := s.B (10^230)
def recutIndex := peak - gap / 2
def volume := s.N * s.B recutIndex
variable {s}
def terminals (n : Index s) := (n.val+1) * tape s
theorem terminals_pos (n : Index s) : 0 < terminals n :=
  Nat.mul_pos (Nat.succ_pos _) (s.B_pos _)
abbrev Terminals (n : Index s) := Fin (terminals n)
def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)
namespace Starter
variable (A : Starter s)
theorem sum_terminals {x : s.Input} {p : A.Profile} (h : A.Allowed x p) :
    ∑ j : p, terminals j.val.index ≤ volume s := by
  simp only [terminals, ← Finset.sum_mul]
  change Capsule.volume p * tape s ≤ _
  exact (Nat.le_trans (BoundCore.R_mul s true (Capsule.volume p) (tape s) { n := 1, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * (10 ^ 30)), t := 0, c := 1 } (BoundCore.R_trans true (Capsule.volume p) (quota s) (BoundCore.v s { n := 1, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 3 }) h.volume (BoundCore.R_mul s true 3 (s.N * s.B (peak - gap)) { n := 0, b := 0, t := 0, c := 3 } { n := 1, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_mul s true s.N (s.B (peak - gap)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B (peak - gap)) (BoundCore.v s { n := 0, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))) BoundCore.peak_eq' BoundCore.gap_eq' (by norm_num))))))) (BoundCore.R_of_eq true (s.B (10 ^ 230)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 30)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 230 200 1 30 ((10 ^ 200) * (10 ^ 30)) (Eq.refl true) (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := (((((10 ^ 200) ^ 3) * (10 ^ 170)) - ((((10 ^ 200) ^ 3) * (10 ^ 70)) - 1)) * ((10 ^ 200) * (10 ^ 30))), t := 0, c := 3 } { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_mul s false s.N (s.B recutIndex) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B recutIndex) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.peak_eq' (BoundCore.eq_div (5 * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.gap_eq' (Eq.refl 2) (by norm_num)) (by norm_num)))))))
theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono (by exact (Nat.le_trans (BoundCore.R_add s true (3 * (fuel s + (3 * 1 + 1))) 5 { n := 0, b := (10 ^ 200), t := 0, c := 6 } 6 1 (BoundCore.R_mul s true 3 (fuel s + (3 * 1 + 1)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 2 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (fuel s) (3 * 1 + 1) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true (3 * 1 + 1) (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_add s true (3 * 1) 1 { n := 0, b := 0, t := 0, c := 3 } 3 1 (BoundCore.R_mul s true 3 1 { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 7 } { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 210)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 210 200 1 10 ((10 ^ 200) * (10 ^ 10)) (Eq.refl true) (by norm_num)))))))
theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 210) + (7 * amountFuel s + 37)) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 9 } 9 1 (BoundCore.R_add s true (s.B (10 ^ 210)) (7 * amountFuel s + 37) { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } 1 8 (BoundCore.R_trans true (s.B (10 ^ 210)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 210)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 210 200 1 10 ((10 ^ 200) * (10 ^ 10)) (Eq.refl true) (by norm_num)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (7 * amountFuel s) 37 { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 7 } 7 1 (BoundCore.R_mul s true 7 (amountFuel s) { n := 0, b := 0, t := 0, c := 7 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (BoundCore.R_of_eq true 7 (BoundCore.v s { n := 0, b := 0, t := 0, c := 7 }) (BoundCore.v_lit s 7)) (BoundCore.R_of_eq true (s.B (10 ^ 220)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 220 200 1 20 ((10 ^ 200) * (10 ^ 20)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_of_eq true 37 (BoundCore.v s { n := 0, b := 0, t := 0, c := 37 }) (BoundCore.v_lit s 37)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 37 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 10 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 225)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 225 200 1 25 ((10 ^ 200) * (10 ^ 25)) (Eq.refl true) (by norm_num)))))))
theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s + s.B (10 ^ 225)) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s) (s.B (10 ^ 225)) { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 225 200 1 25 ((10 ^ 200) * (10 ^ 25)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * (10 ^ 30)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 230)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 30)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 230 200 1 30 ((10 ^ 200) * (10 ^ 30)) (Eq.refl true) (by norm_num)))))))
def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)
theorem word_easy {σ : Type} {w r : ℕ} {S : Signals σ} {k : σ → A.Key} {p : σ → A.Packet}
    (hk : A.data.key.Easy w S r k) (hp : A.packetCodec.Easy w S r p) (i : Fin (tape s)) :
    Bit w S r (fun x => A.word (k x) (p x) i) :=
  (hk.prod hp).patch _ i
def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2
theorem bits_terminal (j : A.Job) (i : Slots j.index) (b : Fin (tape s)) :
    A.bits j (terminal j.index (i, b)) = A.word j.key (j.packets i) b := by
  simp [bits]
theorem bits_inj (n : Index s) {k k' : A.Key} {f f' : Slots n → A.Packet}
    (e : A.bits ⟨k, n, f⟩ = A.bits ⟨k', n, f'⟩) : k = k' ∧ f = f' := by
  have read (i : Slots n) : (k, f i) = (k', f' i) :=
    Codec.patch_injective ((A.data.key.prod A.packetCodec).intoFin A.pair_fast.len_le)
      (funext fun b => by simpa [bits, word] using congrFun e (terminal n (i, b)))
  exact ⟨congrArg Prod.fst (read 0), funext fun i => congrArg Prod.snd (read i)⟩
private theorem card_le {C : Type} {c : Codec C} {w k : ℕ} (h : c.Fast w k) :
    Nat.card C ≤ 2 ^ k := by
  have := Nat.card_le_card_of_injective _ c.encNat.injective
  rw [Nat.card_fin] at this
  exact this.trans (Nat.pow_le_pow_right (by decide) h.len_le)
theorem profile_card (x : s.Input) :
    Nat.card {p // A.Allowed x p} ≤ 2 ^ volume s := by
  refine (Capsule.profile_bound _ (quota s)
    (fun _ h => h.distinct) (fun _ h => h.volume)).trans ?_
  exact (Nat.le_trans (BoundCore.L_pow s true (Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1) (quota s) { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 4 } { n := 1, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 3 } (BoundCore.R_trans true (Nat.card A.Key * (packetLimit s * Nat.card A.Packet) + 1) (Nat.pow 2 ((BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 3 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 4 })) (BoundCore.L_add (Nat.card A.Key * (packetLimit s * Nat.card A.Packet)) 1 (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 3 }) (BoundCore.L_mul s true (Nat.card A.Key) (packetLimit s * Nat.card A.Packet) { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (Nat.card A.Key) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 })) (BoundCore.R_trans true (Nat.card A.Key) (2 ^ fuel s) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (card_le A.data.key_fast) (BoundCore.L_pow s true 2 (fuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_mul s true (packetLimit s) (Nat.card A.Packet) { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (packetLimit s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 160)) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 })) (BoundCore.R_of_eq true (s.B (10 ^ 960)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 160)) })) (BoundCore.eq_L_B s (BoundCore.pow_split 10 960 200 4 160 (((10 ^ 200) ^ 4) * (10 ^ 160)) (Eq.refl true) (by norm_num)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 160)) } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true (Nat.card A.Packet) (2 ^ s.B (10 ^ 225)) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 })) (card_le (packet_fast A)) (BoundCore.L_pow s true 2 (s.B (10 ^ 225)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 225 200 1 25 ((10 ^ 200) * (10 ^ 25)) (Eq.refl true) (by norm_num)))))))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 3 })) (BoundCore.L_lit_hi s 1 0 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 3 } (Eq.refl true)))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 3 }).add 1) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 4 }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 3 }) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 3 } 3 1 (Nat.le_refl (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 3 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_mul s true 3 (s.N * s.B (peak - gap)) { n := 0, b := 0, t := 0, c := 3 } { n := 1, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_mul s true s.N (s.B (peak - gap)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B (peak - gap)) (BoundCore.v s { n := 0, b := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))) BoundCore.peak_eq' BoundCore.gap_eq' (by norm_num))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 1, b := (((((10 ^ 200) ^ 3) * (10 ^ 175)) - ((((10 ^ 200) ^ 3) * (10 ^ 75)) - 1)) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 12 } { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (volume s) { n := 0, b := 0, t := 0, c := 1 } { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_mul s false s.N (s.B recutIndex) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B recutIndex) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.peak_eq' (BoundCore.eq_div (5 * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.gap_eq' (Eq.refl 2) (by norm_num)) (by norm_num))))))))
end Starter
end OAT.Tensor.Diagonal.Recut
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBProfile

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupCalculus
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal
open Classical
variable {σ τ C : Type} {S : Signals σ}
variable {w k l m : ℕ}
namespace Codec.Emits
variable {c : Codec C} {q : σ → C → ℤ}
theorem pull (h : c.Emits w S k q) (f : τ → σ) :
    c.Emits w (S.pull f) k (fun t => q (f t)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{
    dst i := r.dst i ∘ f
    amount i := r.amount i ∘ f
    dst_easy i := (r.dst_easy i).pull _
    amount_easy i := (r.amount_easy i).pull _
    small i t := r.small i _
    spec t := r.spec _
  }⟩⟩
theorem comp {d : Codec τ} {q : τ → C → ℤ} {f : σ → τ}
    (h : c.Emits w d.src k q) (hf : d.Easy w S l f) :
    c.Emits w S (d.len*l + k) (fun s => q (f s)) := by
  apply (h.pull f).after
  rw [pull_src]
  exact hf.make
private theorem padLE [Nonempty C] (h : c.Emits w S k q) {n : ℕ} (hn : k ≤ n) :
    Nonempty (c.Emissions w S k q (Fin n)) := by
  obtain ⟨r⟩ := h.pad
  let e : Fin n ≃ Fin k ⊕ Fin (n-k) := Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hn])
  simpa using Nonempty.intro ((r.add (Emissions.idle Classical.ofNonempty)).reindex e)
theorem by_cases {P : σ → Prop} (h : Test w S k P)
    (yes : c.Emits w (S.pull Subtype.val) l (fun s : {s // P s} => q s.val))
    (no : c.Emits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => q s.val)) :
    c.Emits w S (k+l+m+1) q := by
  cases isEmpty_or_nonempty C
  · exact zero.congr (fun _ c => isEmptyElim c)
  obtain ⟨y⟩ := yes.padLE (n := l+m) (by omega)
  obtain ⟨n⟩ := no.padLE (n := l+m) (by omega)
  refine ⟨Fin (l+m),_,by rw [Fintype.card_fin]; omega,⟨{
    dst i s := if a : P s then y.dst i ⟨s,a⟩ else n.dst i ⟨s,a⟩
    amount i s := if a : P s then y.amount i ⟨s,a⟩ else n.amount i ⟨s,a⟩
    dst_easy i := .by_cases h
      ((y.dst_easy i).congr fun s => by rw [dite_eq_left s.property])
      ((n.dst_easy i).congr fun s => by rw [dite_eq_right s.property])
    amount_easy i := .by_cases h
      ((y.amount_easy i).congr fun s => by rw [dite_eq_left s.property])
      ((n.amount_easy i).congr fun s => by rw [dite_eq_right s.property])
    small i s := ?_
    spec s := ?_
  }⟩⟩
  · split
    · exact (y.mono (k' := k+l+m+1) (by omega)).small i _
    · exact (n.mono (k' := k+l+m+1) (by omega)).small i _
  · by_cases a : P s
    · simp only [a, ↓reduceDIte]
      exact y.spec ⟨s,a⟩
    · simp only [a, ↓reduceDIte]
      exact n.spec ⟨s,a⟩
theorem ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    {q' : σ → C → ℤ} (g : c.Emits w S l q) (i : c.Emits w S m q') :
    c.Emits w S (k+l+m+1) (fun s => if P s then q s else q' s) :=
  by_cases h
    ((g.pull Subtype.val).congr fun s _ => by rw [ite_eq_left s.property])
    ((i.pull Subtype.val).congr fun s _ => by rw [ite_eq_right s.property])
theorem neg (h : c.Emits w S k q) :
    c.Emits w S ((k+2)*(k+3)) (fun s => -q s) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have hk : k ≤ (k+2)*(k+3) := (Nat.le_add_right k 2).trans (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount i s := -r.amount i s
    dst_easy i := (r.mono hk).dst_easy i
    amount_easy i := (r.amount_easy i).neg k (r.small i)
    small i s := by rw [Int.natAbs_neg]; exact (r.mono hk).small i s
    spec s := by
      rw [r.spec s, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a; by_cases e : a = r.dst i s <;> simp [postAt_apply, e]
  }⟩⟩
theorem bound_two (h : c.Emits w S k q) (s : σ) (a : C) :
    (q s a).natAbs ≤ 2^(k+k) := by
  rw [pow_add]
  exact (h.bound s a).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))
def evalCost (n k l : ℕ) := k * ((k+k+2) * (n*(l+k+2) + k + 3))
theorem eval (h : c.Emits w S k q) {d : σ → C} (hd : c.Easy w S l d) :
    Digits w S (evalCost c.len k l) (fun s => q s (d s)) := by
  have hb := h.bound_two
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  simp_rw [r.apply]
  refine (Digits.sum _ (fun i _ =>
    Digits.ite (hd.eq (r.dst_easy i)) (r.amount_easy i) (Digits.const (k:=0) 0))
    (k+k) ?_).mono ?_
  · intro s; exact (r.apply s (d s)) ▸ hb s (d s)
  · exact Nat.mul_le_mul_right _ (by simpa)
def zeroCost (n k : ℕ) := k * ((k+k+2) * (evalCost n k k + 2) + 1)
theorem test_zero (h : c.Emits w S k q) :
    Test w S (zeroCost c.len k) (fun s => q s = 0) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have h := r.emits hI
  refine ((Test.all fun i => (h.eval (r.dst_easy i)).eq
    (.const (k:=0) 0) (k+k) (fun _ => h.bound_two ..) (fun _ => Nat.zero_le _)).mono
    (Nat.mul_le_mul_right _ (by simpa))).congr ?_
  simp [funext_iff]
  intro s
  refine ⟨fun g c => ?_, fun g _ => g _⟩
  by_contra hn
  obtain ⟨i,rfl⟩ := r.hit hn
  exact hn (g i)
end Codec.Emits
variable {α β : Type} {c : Codec C} {a : Codec α} {b : Codec β}
private theorem get_present :
    a.Easy w (a.option.src.pull Subtype.val) 0
      (fun s : {x : Option α // x.isSome} => s.val.get s.property) :=
  ((Codec.Easy.id _).pull Subtype.val).get _
private theorem isSome_test (a : Codec α) :
    Test w a.option.src 0 (fun x => x.isSome) := (Codec.Easy.id _).isSome.test
theorem Digits.optionElim {f : α → ℤ} (h : Digits w a.src k f) (d : ℤ) :
    Digits w a.option.src (k+1) (fun x => x.elim d f) := by
  refine (Digits.by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩
    · cases h
    · rfl
  · refine (Digits.const d).congr ?_
    rintro ⟨(_|x),h⟩
    · rfl
    · exact (h rfl).elim
theorem Codec.Emits.optionElim {f : α → C → ℤ} (h : c.Emits w a.src k f) :
    c.Emits w a.option.src (k+1) (fun x => x.elim 0 f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩ _
    · cases h
    · rfl
  · refine zero.congr ?_
    rintro ⟨(_|x),h⟩ _
    · rfl
    · exact (h rfl).elim
theorem Codec.Easy.optionMap {f : α → β} (h : b.Easy w a.src k f) :
    b.option.Easy w a.option.src (k+1) (Option.map f) := by
  refine (by_cases (l:=k) (m:=0) (isSome_test a) ?_ ?_).mono (by simp)
  · refine ((h.some.comp get_present).mono (by simp)).congr ?_
    rintro ⟨(_|x),h⟩
    · cases h
    · rfl
  · refine (const none).congr ?_
    rintro ⟨(_|x),h⟩
    · rfl
    · exact (h rfl).elim
theorem Bit.sumElim {f : α → Bool} {g : β → Bool}
    (h : Bit w a.src k f) (i : Bit w b.src l g) :
    Bit w (a.sum b).src (k+l+1) (Sum.elim f g) := by
  have t := Codec.Easy.id (w:=w) (k:=0) (a.sum b)
  refine (by_cases (l:=k) (m:=l) t.isLeft.test ?_ ?_).mono (by simp)
  · refine ((h.comp ((t.pull Subtype.val).getLeft fun s => s.property)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩
    · rfl
    · cases h
  · have hr (s : {s : α ⊕ β // ¬ s.isLeft}) : s.val.isRight := by
      rcases s with ⟨(x|y),h⟩
      · exact (h rfl).elim
      · rfl
    refine ((i.comp ((t.pull Subtype.val).getRight hr)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩
    · exact (h rfl).elim
    · rfl
end OAT.Tensor.Diagonal
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupCalculus

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBSlabs
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
variable {s : Scale}
namespace Starter
variable (A : Starter s)
abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
abbrev Guess (n : Index s) := A.Field n × A.Vec
variable (n : Index s)
abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)
def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩
def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)
def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0
private theorem slots_card : Nat.card (Slots n) ≤ packetLimit s := by
  rw [Nat.card_fin]; exact n.isLt
private theorem codec_fast : (A.codec n).Fast (width s) (s.B (10^1100)) := by
  refine ((A.data.key_fast.prod (.pi fun _ => A.packet_fast)).prod
    (.pi fun _ => A.data.row_fast.option)).mono ?_
  rw [Nat.card_fin (block s)]
  exact (Nat.le_trans (BoundCore.R_add s true (fuel s + Nat.card (Slots n) * (s.B (10 ^ 225) + 1) + 1 + block s * (3 * fuel s + 1 + 1)) 1 { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 5 } 5 1 (BoundCore.R_add s true (fuel s + Nat.card (Slots n) * (s.B (10 ^ 225) + 1) + 1) (block s * (3 * fuel s + 1 + 1)) { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 4 } 4 1 (BoundCore.R_add s true (fuel s + Nat.card (Slots n) * (s.B (10 ^ 225) + 1)) 1 { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (fuel s) (Nat.card (Slots n) * (s.B (10 ^ 225) + 1)) { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (Nat.card (Slots n)) (s.B (10 ^ 225) + 1) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 2 } (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (slots_card n) (BoundCore.R_of_eq true (s.B (10 ^ 960)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 960 200 4 160 (((10 ^ 200) ^ 4) * (10 ^ 160)) (Eq.refl true) (by norm_num))))) (BoundCore.R_add s true (s.B (10 ^ 225)) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 225 200 1 25 ((10 ^ 200) * (10 ^ 25)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true (block s * (3 * fuel s + 1 + 1)) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 5 }) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 1 }) (BoundCore.R_mul s true (block s) (3 * fuel s + 1 + 1) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 5 } (BoundCore.R_of_eq true (s.B (10 ^ 950)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num)))) (BoundCore.R_add s true (3 * fuel s + 1) 1 { n := 0, b := (10 ^ 200), t := 0, c := 4 } 4 1 (BoundCore.R_add s true (3 * fuel s) 1 { n := 0, b := (10 ^ 200), t := 0, c := 3 } 3 1 (BoundCore.R_mul s true 3 (fuel s) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 5 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 135))) + 1) * ((10 ^ 200) * (10 ^ 25))), t := 0, c := 6 } { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 1100)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 1100 200 5 100 (((10 ^ 200) ^ 5) * (10 ^ 100)) (Eq.refl true) (by norm_num))))))
private theorem guess_key :
    A.data.key.Easy (width s) (A.codec n).src 0 (fun g => g.1.1) :=
  (Codec.Easy.id (A.codec n)).fst.fst
private theorem guess_packet (i : Slots n) :
    A.packetCodec.Easy (width s) (A.codec n).src 0 (fun g => g.1.2 i) :=
  (Codec.Easy.id (A.codec n)).fst.snd.apply i
private theorem guess_row (i : Fin (block s)) :
    A.data.row.option.Easy (width s) (A.codec n).src 0 (fun g => g.2 i) :=
  (Codec.Easy.id (A.codec n)).snd.apply i
private theorem lab_easy :
    (Codec.word (Terminals n)).Easy (width s) (A.codec n).src 0 (A.lab n) :=
  fun t => A.word_easy (A.guess_key n) (A.guess_packet n ((terminal n).symm t).1)
    ((terminal n).symm t).2
private theorem test_sorted :
    Test (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.Sorted (A.job n g)) := by
  let z : Signed (amountFuel s) := ⟨0, Nat.zero_le _⟩
  have nonzero := Test.all fun i => ((A.guess_packet n i).snd.eq_const z).not
  have inc := Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i < j)).imp
      ((A.guess_packet n i).fst.order_lt (A.guess_packet n j).fst)
  refine ((nonzero.and inc).mono ?_).congr fun g => ?_
  · rw [Codec.len_signed]
    exact (Nat.le_trans (BoundCore.R_add s true (Nat.card (Slots n) * ((amountFuel s + 2) * (0 + 2) + 1 + 1) + Nat.card (Slots n) * (Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) + 1)) 1 { n := 0, b := (((2 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 10 } 10 1 (BoundCore.R_add s true (Nat.card (Slots n) * ((amountFuel s + 2) * (0 + 2) + 1 + 1)) (Nat.card (Slots n) * (Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) + 1)) { n := 0, b := (((2 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } 1 9 (BoundCore.R_trans true (Nat.card (Slots n) * ((amountFuel s + 2) * (0 + 2) + 1 + 1)) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 140))) + 1) * ((10 ^ 200) * (10 ^ 20))), t := 0, c := 6 }) (BoundCore.v s { n := 0, b := (((2 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_mul s true (Nat.card (Slots n)) ((amountFuel s + 2) * (0 + 2) + 1 + 1) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 6 } (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (slots_card n) (BoundCore.R_of_eq true (s.B (10 ^ 960)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 960 200 4 160 (((10 ^ 200) ^ 4) * (10 ^ 160)) (Eq.refl true) (by norm_num))))) (BoundCore.R_add s true ((amountFuel s + 2) * (0 + 2) + 1) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 5 } 5 1 (BoundCore.R_add s true ((amountFuel s + 2) * (0 + 2)) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 4 } 4 1 (BoundCore.R_mul s true (amountFuel s + 2) (0 + 2) { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_add s true (amountFuel s) 2 { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 220)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 220 200 1 20 ((10 ^ 200) * (10 ^ 20)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true 0 2 { n := 0, b := 0, t := 0, c := 0 } 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 140))) + 1) * ((10 ^ 200) * (10 ^ 20))), t := 0, c := 6 } { n := 0, b := (((2 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (Nat.card (Slots n)) (Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) + 1) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 9 } (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (slots_card n) (BoundCore.R_of_eq true (s.B (10 ^ 960)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 960 200 4 160 (((10 ^ 200) ^ 4) * (10 ^ 160)) (Eq.refl true) (by norm_num))))) (BoundCore.R_add s true (Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1)) 1 { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 8 } 8 1 (BoundCore.R_mul s true (Nat.card (Slots n)) (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 8 } (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (slots_card n) (BoundCore.R_of_eq true (s.B (10 ^ 960)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 960 200 4 160 (((10 ^ 200) ^ 4) * (10 ^ 160)) (Eq.refl true) (by norm_num))))) (BoundCore.R_add s true (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 7 } 7 1 (BoundCore.R_add s true (0 + (A.publicCodec.len + 3) * (0 + 0 + 3)) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 6 } 6 1 (BoundCore.R_add s true 0 ((A.publicCodec.len + 3) * (0 + 0 + 3)) { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 0 } 0 6 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 0 })) (BoundCore.R_mul s true (A.publicCodec.len + 3) (0 + 0 + 3) { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true A.publicCodec.len 3 { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true A.publicCodec.len (s.B (10 ^ 210)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (public_fast A).len_le (BoundCore.R_of_eq true (s.B (10 ^ 210)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 210 200 1 10 ((10 ^ 200) * (10 ^ 10)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (0 + 0) 3 { n := 0, b := 0, t := 0, c := 0 } 0 3 (BoundCore.R_add s true 0 0 { n := 0, b := 0, t := 0, c := 0 } 0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((2 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((2 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((2 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 11 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 980 200 4 180 (((10 ^ 200) ^ 4) * (10 ^ 180)) (Eq.refl true) (by norm_num))))))
  · simp only [z, Subtype.ext_iff]; rfl
private theorem test_ordered :
    Test (width s) (A.codec n).src (s.B (10^980)) (fun g => A.Ordered g.2) := by
  refine (Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i ≤ j)).imp
      ((A.guess_row n i).order_le (A.guess_row n j))).mono ?_
  rw [Nat.card_fin, Codec.len_option]
  exact (Nat.le_trans (BoundCore.R_mul s true (block s) (block s * (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1) + 1) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 13 } (BoundCore.R_of_eq true (s.B (10 ^ 950)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num)))) (BoundCore.R_add s true (block s * (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1)) 1 { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 12 } 12 1 (BoundCore.R_mul s true (block s) (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1 + 1) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 12 } (BoundCore.R_of_eq true (s.B (10 ^ 950)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num)))) (BoundCore.R_add s true (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1) 1 { n := 0, b := (10 ^ 200), t := 0, c := 11 } 11 1 (BoundCore.R_add s true (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1)) 1 { n := 0, b := (10 ^ 200), t := 0, c := 10 } 10 1 (BoundCore.R_add s true 0 ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) { n := 0, b := (10 ^ 200), t := 0, c := 0 } 0 10 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 200), t := 0, c := 0 })) (BoundCore.R_add s true ((1 + A.data.row.len + 3) * (0 + 0 + 3)) 1 { n := 0, b := (10 ^ 200), t := 0, c := 9 } 9 1 (BoundCore.R_mul s true (1 + A.data.row.len + 3) (0 + 0 + 3) { n := 0, b := (10 ^ 200), t := 0, c := 3 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true (1 + A.data.row.len) 3 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true 1 A.data.row.len { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_trans true A.data.row.len (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) A.data.row_fast.len_le (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (0 + 0) 3 { n := 0, b := 0, t := 0, c := 0 } 0 3 (BoundCore.R_add s true 0 0 { n := 0, b := 0, t := 0, c := 0 } 0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((2 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 13 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 980 200 4 180 (((10 ^ 200) ^ 4) * (10 ^ 180)) (Eq.refl true) (by norm_num))))))
private theorem test_pure :
    Test (width s) (A.codec n).src (s.B (10^980)) (fun g => A.Pure g.1.1 g.2) := by
  refine ((Test.all fun i =>
    (A.guess_row n i).isSome.test.imp
      ((A.data.key_easy.optionMap.comp (A.guess_row n i)).eq
        (A.guess_key n).some)).mono ?_).congr fun g => ?_
  · simp only [Nat.card_fin, Codec.len_option]
    exact (Nat.le_trans (BoundCore.R_mul s true (block s) (0 + (1 + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2) + 1 + 1) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 } { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 8 } (BoundCore.R_of_eq true (s.B (10 ^ 950)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num)))) (BoundCore.R_add s true (0 + (1 + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2) + 1) 1 { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 7 } 7 1 (BoundCore.R_add s true (0 + (1 + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2)) 1 { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 6 } 6 1 (BoundCore.R_add s true 0 ((1 + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2)) { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 0 } 0 6 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 0 })) (BoundCore.R_mul s true (1 + A.data.key.len) ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2) { n := 0, b := (10 ^ 200), t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 3 } (BoundCore.R_add s true 1 A.data.key.len { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_trans true A.data.key.len (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) A.data.key_fast.len_le (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (BoundCore.R_add s true ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0) 2 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true ((1 + A.data.row.len) * 0 + (fuel s + 1)) 0 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 0 (BoundCore.R_add s true ((1 + A.data.row.len) * 0) (fuel s + 1) { n := 0, b := (10 ^ 200), t := 0, c := 0 } 0 2 (BoundCore.R_mul s true (1 + A.data.row.len) 0 { n := 0, b := (10 ^ 200), t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 0 } (BoundCore.R_add s true 1 A.data.row.len { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_trans true A.data.row.len (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) A.data.row_fast.len_le (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_add s true (fuel s) 1 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 200), t := 0, c := 0 }))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 2) * (10 ^ 200)), t := 0, c := 8 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 980 200 4 180 (((10 ^ 200) ^ 4) * (10 ^ 180)) (Eq.refl true) (by norm_num))))))
  · constructor
    · intro h r hr
      obtain ⟨i, hi⟩ := (mem_contents ..).mp hr
      simpa [hi] using h i
    · intro h i
      cases hi : g.2 i with
      | none => simp
      | some r => simpa using h r ((mem_contents ..).mpr ⟨i, hi⟩)
private theorem emissions_row :
    A.publicCodec.Emits (width s) A.data.row.src (s.B (10^260)) A.publicRow := by
  have hextra : Codec.bool.option.Emits (width s) A.data.row.src (s.B (10^250))
      (fun r => extra 1 (A.exp r) (-A.exp r)) := by
    refine .dense ?_ ?_ ?_
    · rintro (_ | (_ | _))
      · exact .const _
      · exact (A.data.exp_easy.neg _ A.data.exp_small).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (fuel s + 2) (fuel s + 3) { n := 0, b := (10 ^ 200), t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 2 } (BoundCore.R_add s true (fuel s) 2 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (fuel s) 3 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (2 * (10 ^ 200)), t := 0, c := 4 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))))))
      · exact A.data.exp_easy.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))))))
    · rintro r (_ | (_ | _))
      · exact Nat.one_le_pow _ _ (by decide)
      · rw [extra, Int.natAbs_neg]; exact (Nat.le_trans (BoundCore.R_trans true (A.exp r).natAbs (2 ^ fuel s) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (A.data.exp_small r) (BoundCore.L_pow s true 2 (fuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 250)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))))))
      · rw [extra]; exact (Nat.le_trans (BoundCore.R_trans true (A.exp r).natAbs (2 ^ fuel s) (Nat.pow 2 (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 })) (A.data.exp_small r) (BoundCore.L_pow s true 2 (fuel s) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 250)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))))))
    · rw [Fintype.card_option, Fintype.card_bool]
      exact (Nat.le_trans (BoundCore.R_add s true 2 1 { n := 0, b := 0, t := 0, c := 2 } 2 1 (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num))))))
  exact (A.data.charge_emits.sumElim hextra).mono (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s) (s.B (10 ^ 250)) { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 260)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 260 200 1 60 ((10 ^ 200) * (10 ^ 60)) (Eq.refl true) (by norm_num)))))))
private theorem emissions_guessed :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.publicSum (contents g.2)) := by
  simp_rw [publicSum, total_contents]
  refine (Codec.Emits.sum fun i => A.emissions_row.optionElim.comp (A.guess_row n i)).mono ?_
  rw [Fintype.card_fin, Nat.mul_zero]
  exact (Nat.le_trans (BoundCore.R_mul s true (block s) (0 + (s.B (10 ^ 260) + 1)) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 2 } (BoundCore.R_of_eq true (s.B (10 ^ 950)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num)))) (BoundCore.R_add s true 0 (s.B (10 ^ 260) + 1) { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 0 } 0 2 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 0 })) (BoundCore.R_add s true (s.B (10 ^ 260)) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 260)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 260 200 1 60 ((10 ^ 200) * (10 ^ 60)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 90))) + 1) * ((10 ^ 200) * (10 ^ 60))), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 980 200 4 180 (((10 ^ 200) ^ 4) * (10 ^ 180)) (Eq.refl true) (by norm_num))))))
theorem posting {σ : Type} {w : ℕ} {S : Signals σ} {p : σ → A.Packet}
    (hp : A.packetCodec.Easy w S (amountFuel s) p) :
    A.publicCodec.Emits w S (amountFuel s)
      (fun x => postAt (p x).1 (p x).2.val) :=
  .single hp.fst hp.snd.signed_val (fun _ => (p _).2.property) (s.B_pos _)
private theorem emissions_summary :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (10^980))
      (fun g => A.summary (A.job n g)) := by
  refine (Codec.Emits.sum fun i => A.posting
    ((A.guess_packet n i).mono (Nat.zero_le _))).mono ?_
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.le_trans (BoundCore.R_mul s true (Nat.card (Slots n)) (amountFuel s) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (slots_card n) (BoundCore.R_of_eq true (s.B (10 ^ 960)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 960 200 4 160 (((10 ^ 200) ^ 4) * (10 ^ 160)) (Eq.refl true) (by norm_num))))) (BoundCore.R_of_eq true (s.B (10 ^ 220)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 220 200 1 20 ((10 ^ 200) * (10 ^ 20)) (Eq.refl true) (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 140))) + 1) * ((10 ^ 200) * (10 ^ 20))), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 980 200 4 180 (((10 ^ 200) ^ 4) * (10 ^ 180)) (Eq.refl true) (by norm_num))))))
private theorem test_pass :
    Test (width s) (A.codec n).src (s.B (10^1000))
      (fun g => A.Pass (A.job n g) g.2) := by
  have emissions := ((A.emissions_guessed n).add (A.emissions_summary n).neg).mono
    (k' := s.B (10^990)) (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 980)) ((s.B (10 ^ 980) + 2) * (s.B (10 ^ 980) + 3)) { n := 0, b := (2 * (((10 ^ 200) ^ 4) * (10 ^ 180))), t := 0, c := 1 } 1 4 (BoundCore.R_trans true (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (2 * (((10 ^ 200) ^ 4) * (10 ^ 180))), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 980 200 4 180 (((10 ^ 200) ^ 4) * (10 ^ 180)) (Eq.refl true) (by norm_num)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } { n := 0, b := (2 * (((10 ^ 200) ^ 4) * (10 ^ 180))), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (s.B (10 ^ 980) + 2) (s.B (10 ^ 980) + 3) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 2 } (BoundCore.R_add s true (s.B (10 ^ 980)) 2 { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 980 200 4 180 (((10 ^ 200) ^ 4) * (10 ^ 180)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (s.B (10 ^ 980)) 3 { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 980 200 4 180 (((10 ^ 200) ^ 4) * (10 ^ 180)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (2 * (((10 ^ 200) ^ 4) * (10 ^ 180))), t := 0, c := 5 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 990)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 990 200 4 190 (((10 ^ 200) ^ 4) * (10 ^ 190)) (Eq.refl true) (by norm_num)))))))
  refine ((A.test_sorted n).and ((A.test_ordered n).and ((A.test_pure n).and
    (emissions.test_zero.congr fun _ => sub_eq_zero)))).mono ?_
  exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 980) + (s.B (10 ^ 980) + (s.B (10 ^ 980) + Codec.Emits.zeroCost A.publicCodec.len (s.B (10 ^ 990)) + 1) + 1)) 1 { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 54 } 54 1 (BoundCore.R_add s true (s.B (10 ^ 980)) (s.B (10 ^ 980) + (s.B (10 ^ 980) + Codec.Emits.zeroCost A.publicCodec.len (s.B (10 ^ 990)) + 1) + 1) { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } 1 53 (BoundCore.R_trans true (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 980 200 4 180 (((10 ^ 200) ^ 4) * (10 ^ 180)) (Eq.refl true) (by norm_num)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.B (10 ^ 980) + (s.B (10 ^ 980) + Codec.Emits.zeroCost A.publicCodec.len (s.B (10 ^ 990)) + 1)) 1 { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 52 } 52 1 (BoundCore.R_add s true (s.B (10 ^ 980)) (s.B (10 ^ 980) + Codec.Emits.zeroCost A.publicCodec.len (s.B (10 ^ 990)) + 1) { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } 1 51 (BoundCore.R_trans true (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 980 200 4 180 (((10 ^ 200) ^ 4) * (10 ^ 180)) (Eq.refl true) (by norm_num)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.B (10 ^ 980) + Codec.Emits.zeroCost A.publicCodec.len (s.B (10 ^ 990))) 1 { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 50 } 50 1 (BoundCore.R_add s true (s.B (10 ^ 980)) (Codec.Emits.zeroCost A.publicCodec.len (s.B (10 ^ 990))) { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } 1 49 (BoundCore.R_trans true (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 980)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 980 200 4 180 (((10 ^ 200) ^ 4) * (10 ^ 180)) (Eq.refl true) (by norm_num)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 180)), t := 0, c := 1 } { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (s.B (10 ^ 990)) ((s.B (10 ^ 990) + s.B (10 ^ 990) + 2) * (Codec.Emits.evalCost A.publicCodec.len (s.B (10 ^ 990)) (s.B (10 ^ 990)) + 2) + 1) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 } { n := 0, b := (((4 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 49 } (BoundCore.R_of_eq true (s.B (10 ^ 990)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 990 200 4 190 (((10 ^ 200) ^ 4) * (10 ^ 190)) (Eq.refl true) (by norm_num)))) (BoundCore.R_add s true ((s.B (10 ^ 990) + s.B (10 ^ 990) + 2) * (Codec.Emits.evalCost A.publicCodec.len (s.B (10 ^ 990)) (s.B (10 ^ 990)) + 2)) 1 { n := 0, b := (((4 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 48 } 48 1 (BoundCore.R_mul s true (s.B (10 ^ 990) + s.B (10 ^ 990) + 2) (Codec.Emits.evalCost A.publicCodec.len (s.B (10 ^ 990)) (s.B (10 ^ 990)) + 2) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 3 } { n := 0, b := (((3 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 16 } (BoundCore.R_add s true (s.B (10 ^ 990) + s.B (10 ^ 990)) 2 { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B (10 ^ 990)) (s.B (10 ^ 990)) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 990)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 990 200 4 190 (((10 ^ 200) ^ 4) * (10 ^ 190)) (Eq.refl true) (by norm_num)))) (BoundCore.R_of_eq true (s.B (10 ^ 990)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 990 200 4 190 (((10 ^ 200) ^ 4) * (10 ^ 190)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (Codec.Emits.evalCost A.publicCodec.len (s.B (10 ^ 990)) (s.B (10 ^ 990))) 2 { n := 0, b := (((3 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 15 } 15 1 (BoundCore.R_mul s true (s.B (10 ^ 990)) ((s.B (10 ^ 990) + s.B (10 ^ 990) + 2) * (A.publicCodec.len * (s.B (10 ^ 990) + s.B (10 ^ 990) + 2) + s.B (10 ^ 990) + 3)) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 } { n := 0, b := (((2 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 15 } (BoundCore.R_of_eq true (s.B (10 ^ 990)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 990 200 4 190 (((10 ^ 200) ^ 4) * (10 ^ 190)) (Eq.refl true) (by norm_num)))) (BoundCore.R_mul s true (s.B (10 ^ 990) + s.B (10 ^ 990) + 2) (A.publicCodec.len * (s.B (10 ^ 990) + s.B (10 ^ 990) + 2) + s.B (10 ^ 990) + 3) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 3 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 5 } (BoundCore.R_add s true (s.B (10 ^ 990) + s.B (10 ^ 990)) 2 { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B (10 ^ 990)) (s.B (10 ^ 990)) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 990)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 990 200 4 190 (((10 ^ 200) ^ 4) * (10 ^ 190)) (Eq.refl true) (by norm_num)))) (BoundCore.R_of_eq true (s.B (10 ^ 990)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 990 200 4 190 (((10 ^ 200) ^ 4) * (10 ^ 190)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (A.publicCodec.len * (s.B (10 ^ 990) + s.B (10 ^ 990) + 2) + s.B (10 ^ 990)) 3 { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 4 } 4 1 (BoundCore.R_add s true (A.publicCodec.len * (s.B (10 ^ 990) + s.B (10 ^ 990) + 2)) (s.B (10 ^ 990)) { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 3 } 3 1 (BoundCore.R_mul s true A.publicCodec.len (s.B (10 ^ 990) + s.B (10 ^ 990) + 2) { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 3 } (BoundCore.R_trans true A.publicCodec.len (s.B (10 ^ 210)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (public_fast A).len_le (BoundCore.R_of_eq true (s.B (10 ^ 210)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 210 200 1 10 ((10 ^ 200) * (10 ^ 10)) (Eq.refl true) (by norm_num))))) (BoundCore.R_add s true (s.B (10 ^ 990) + s.B (10 ^ 990)) 2 { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B (10 ^ 990)) (s.B (10 ^ 990)) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 990)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 990 200 4 190 (((10 ^ 200) ^ 4) * (10 ^ 190)) (Eq.refl true) (by norm_num)))) (BoundCore.R_of_eq true (s.B (10 ^ 990)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 990 200 4 190 (((10 ^ 200) ^ 4) * (10 ^ 190)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true (s.B (10 ^ 990)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 990)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 990 200 4 190 (((10 ^ 200) ^ 4) * (10 ^ 190)) (Eq.refl true) (by norm_num)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 190)), t := 0, c := 1 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((3 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (((3 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((4 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((4 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((5 * (((10 ^ 200) ^ 3) * (10 ^ 180))) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 55 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 1000)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 1000 200 5 0 ((10 ^ 200) ^ 5) (Eq.refl true) (by norm_num))))))
private theorem wt_easy :
    Digits (width s) (A.codec n).src (s.B (10^1100)) (A.wt n) := by
  unfold wt
  simp only [Soup.weights, prod_contents]
  refine (Digits.ite (A.test_pass n)
    (Digits.prod_sign _ (fun i _ => (A.data.weight_easy.optionElim 1).comp (A.guess_row n i)) ?_)
    (Digits.const (k := 0) 0)).mono ?_
  · intro i _ g
    cases g.2 i with
    | none => exact Nat.le_refl _
    | some r =>
      have := A.weight_bound r
      simpa [← Int.ofNat_le, Int.natCast_natAbs] using this
  · rw [Finset.card_univ, Fintype.card_fin, Nat.mul_zero]
    exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 1000) + block s * (2 * (0 + (fuel s + 1) + 6)) + 0) 1 { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B (10 ^ 1000) + block s * (2 * (0 + (fuel s + 1) + 6))) 0 { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 2 } 2 0 (BoundCore.R_add s true (s.B (10 ^ 1000)) (block s * (2 * (0 + (fuel s + 1) + 6))) { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 1000)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 1000 200 5 0 ((10 ^ 200) ^ 5) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true (block s * (2 * (0 + (fuel s + 1) + 6))) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 6 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.R_mul s true (block s) (2 * (0 + (fuel s + 1) + 6)) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 6 } (BoundCore.R_of_eq true (s.B (10 ^ 950)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 150)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 950 200 4 150 (((10 ^ 200) ^ 4) * (10 ^ 150)) (Eq.refl true) (by norm_num)))) (BoundCore.R_mul s true 2 (0 + (fuel s + 1) + 6) { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 3 } (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_add s true (0 + (fuel s + 1)) 6 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true 0 (fuel s + 1) { n := 0, b := (10 ^ 200), t := 0, c := 0 } 0 2 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 200), t := 0, c := 0 })) (BoundCore.R_add s true (fuel s) 1 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v_lit s 6)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 6 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 150))) + 1) * (10 ^ 200)), t := 0, c := 6 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 0 }))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) ^ 5), t := 0, c := 3 } { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 1100)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 1100 200 5 100 (((10 ^ 200) ^ 5) * (10 ^ 100)) (Eq.refl true) (by norm_num))))))
private theorem wt_bound (g : A.Guess n) : |A.wt n g| ≤ 1 := by
  have small (m : Multiset A.Row) : |A.weights m| ≤ 1 := by
    induction m using Multiset.induction_on with
    | empty => simp [Soup.weights]
    | cons r m ih =>
      rw [Soup.weights, Multiset.map_cons, Multiset.prod_cons, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (A.weight_bound r)).trans ih
  unfold wt
  split
  · exact small _
  · simp
theorem sum_mask {I M : Type} [Fintype I] [AddCommMonoid M]
    (p : I → Prop) [DecidablePred p] (f : I → M) :
    ∑ i, (if p i then f i else 0) = ∑ᶠ i : {i // p i}, f i.val := by
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype p]
  rw [Finset.sum_eq_zero (fun i (_ : i ∈ (Finset.univ : Finset {i // ¬p i})) => ite_eq_right i.property),
    add_zero]
  exact Finset.sum_congr rfl fun i _ => ite_eq_left i.property
private theorem compiled_sum (j : A.Job) :
    (∑ᶠ g, if A.lab j.index g = A.bits j then A.wt j.index g else 0) =
      A.factor j := by
  let := Fintype.ofFinite (A.Field j.index)
  let := Fintype.ofFinite A.Vec
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem (j.key, j.packets) (Finset.mem_univ _)]
  · simp only [lab, job, wt, ite_true]
    exact sum_mask (A.Pass j) _
  · rintro ⟨k, f⟩ _ h
    refine Finset.sum_eq_zero fun v _ => ite_eq_right ?_
    intro e
    obtain ⟨h₁, h₂⟩ := A.bits_inj _ (k := k) (f := f)
      (k' := j.key) (f' := j.packets) e
    exact h (Prod.ext h₁ h₂)
theorem slabs :
    ∃ S : (n : Index s) → Slab (terminals n),
      (∀ n, (S n).Small (s.B (10^1400)) (s.B 10000)) ∧
      (∀ j : A.Job, (S j.index).value (A.bits j) = A.factor j) := by
  choose S small value using fun n => (A.codec_fast n).slab
    ((A.lab_easy n).mono (Nat.zero_le _)) (A.wt_easy n) (A.wt_bound n)
  refine ⟨S, fun n => (small n).mono ?_ (by exact (Nat.le_trans (BoundCore.R_add s true (width s) 10 { n := 0, b := 1000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 1000) (BoundCore.v s { n := 0, b := 1000, t := 0, c := 1 }) (BoundCore.v_B s 1000)) (BoundCore.R_trans true 10 (BoundCore.v s { n := 0, b := 0, t := 0, c := 10 }) (BoundCore.v s { n := 0, b := 1000, t := 0, c := 1 }) (BoundCore.R_of_eq true 10 (BoundCore.v s { n := 0, b := 0, t := 0, c := 10 }) (BoundCore.v_lit s 10)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 10 } { n := 0, b := 1000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000, t := 0, c := 2 } { n := 0, b := 10000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 10000) (BoundCore.v s { n := 0, b := 10000, t := 0, c := 1 }) (BoundCore.v_B s 10000))))),
    fun j => (value _ _).trans (A.compiled_sum j)⟩
  exact (Nat.le_trans (BoundCore.R_pow s true (terminals n + s.B (10 ^ 1100) + 6) 4 { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 3 } (BoundCore.R_add s true (terminals n + s.B (10 ^ 1100)) 6 { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (terminals n) (s.B (10 ^ 1100)) { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (terminals n) (BoundCore.v s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 130))) + 1) * ((10 ^ 200) * (10 ^ 30))), t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.R_mul s true (↑n + 1) (tape s) { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 30)), t := 0, c := 1 } (BoundCore.R_add s true (↑n) 1 { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (↑n) (packetLimit s) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (Nat.le_of_lt n.isLt) (BoundCore.R_of_eq true (s.B (10 ^ 960)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 960 200 4 160 (((10 ^ 200) ^ 4) * (10 ^ 160)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 200) ^ 4) * (10 ^ 160)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_of_eq true (s.B (10 ^ 230)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 30)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 230 200 1 30 ((10 ^ 200) * (10 ^ 30)) (Eq.refl true) (by norm_num))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((1 * (((10 ^ 200) ^ 3) * (10 ^ 130))) + 1) * ((10 ^ 200) * (10 ^ 30))), t := 0, c := 2 } { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 1100)) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 1100 200 5 100 (((10 ^ 200) ^ 5) * (10 ^ 100)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v s { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.R_of_eq true 6 (BoundCore.v s { n := 0, b := 0, t := 0, c := 6 }) (BoundCore.v_lit s 6)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 6 } { n := 0, b := (((10 ^ 200) ^ 5) * (10 ^ 100)), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (4 * (((10 ^ 200) ^ 5) * (10 ^ 100))), t := 0, c := 81 } { n := 0, b := ((10 ^ 200) ^ 7), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 1400)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 7), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 1400 200 7 0 ((10 ^ 200) ^ 7) (Eq.refl true) (by norm_num))))))
end Starter
structure Stage (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S
namespace Stage
theorem obtain_stage (h : HasCompression) :
    ∃ T, ∀ (s : Scale), T ≤ s.T → ∀ A : Starter s, Nonempty (Stage A) := by
  obtain ⟨T, hT⟩ := h (10^1400) recutIndex 10000 (by decide)
  refine ⟨T, fun s hs A => ?_⟩
  obtain ⟨S, small, spec⟩ := A.slabs
  obtain ⟨C⟩ := hT s hs S terminals_pos small
  exact ⟨⟨S, spec, C⟩⟩
variable {A : Starter s} (E : Stage A)
abbrev kit (n : Index s) := E.C.kit n
abbrev gate := E.C.costGate
def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)
def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val
theorem bundle_near (x : s.Input) (p : A.Profile) (h : A.Allowed x p) :
    Near (err (volume s * s.B 1))
      (cash (A.temperature p) * ((∏ j : p, A.factor j.val : ℤ) : ℝ))
      (E.bundle p) := by
  simp_rw [← E.spec]
  exact E.C.near _ (A.sum_terminals h) _ _ (A.temperature_le h)
theorem value_near (x : s.Input) :
    Near (1/4) (A.val x) (E.value x) := by
  let := Fintype.ofFinite A.Job
  rw [show (1:ℝ)/4 = err 2 by norm_num [err], A.val_eq, value,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Near.sum_budget (fun p _ => E.bundle_near x _ p.property)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact A.profile_card x)
    (by exact (Nat.le_trans (BoundCore.R_add s true (volume s) 2 { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } 1 1 (BoundCore.R_mul s true s.N (s.B recutIndex) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B recutIndex) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.peak_eq' (BoundCore.eq_div (5 * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.gap_eq' (Eq.refl 2) (by norm_num)) (by norm_num))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 2 } { n := 1, b := (((10 ^ 200) ^ 5) - ((5 * (((10 ^ 200) ^ 4) * (10 ^ 99))) - 1)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_mul s false (volume s) (s.B 1) { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (BoundCore.R_mul s false s.N (s.B recutIndex) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B recutIndex) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.peak_eq' (BoundCore.eq_div (5 * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.gap_eq' (Eq.refl 2) (by norm_num)) (by norm_num))))) (BoundCore.R_of_eq false (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))))))
abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)
def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows
def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)
def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)
def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  cash (E.exponent p v) *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)
theorem bounds {x : s.Input} {p : A.Profile} (h : A.Allowed x p)
    {v : Jobs.Choices E.State p} (hv : E.Accept p v) :
    (∑ j : p, (v j).rows.card ≤ volume s * s.B 1) ∧
    -(s.D : ℤ) ≤ E.exponent p v ∧ E.exponent p v ≤ 0 :=
  E.C.bounds _ (A.sum_terminals h) _ _ (A.temperature_le h) v hv
theorem bundle_eq (p : A.Profile) :
    E.bundle p = ∑ᶠ v : {v // E.Accept p v}, E.term p v.val := by
  let : DecidableEq p := fun _ _ => propDecidable _
  simp only [bundle, bundleValue]
  rw [Starter.sum_mask]
  rfl
end Stage
end OAT.Tensor.Diagonal.Recut
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBSlabs

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBRows
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
variable {s : Scale}
def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩
namespace Starter
variable (A : Starter s)
abbrev Worker := A.Key × Index s
def worker (j : A.Job) : A.Worker := (j.key, j.index)
def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)
end Starter
namespace Stage
variable {A : Starter s} (E : Stage A)
abbrev Tile := Σ n, (E.kit n).R
abbrev Color := Σ n, (E.kit n).K
def tileBit (t : E.Tile) := (E.kit t.1).bit t.2
def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm
def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst
def position (t : E.Tile) := (E.label t).map Prod.snd
theorem slot_position (t : E.Tile) (i : Slots t.1) (b : Fin (tape s)) :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some ((E.kit t.1).terminal t.2)
  · simp [slot, position, label, ht]
  · obtain ⟨⟨_, _⟩, rfl⟩ := (terminal _).surjective a
    simp [slot, position, label, ht]
def Anchor (t : E.Tile) := E.position t = some (first s)
abbrev Raw := (A.Key × E.Tile) × A.Packet
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank
abbrev Row := {r // E.Allowed r}
def key (r : E.Row) := r.val.1.1
def tile (r : E.Row) := r.val.1.2
def packet (r : E.Row) := r.val.2
def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)
def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => ite_eq_right h⟩
def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)
theorem emit_tagged (j : A.Job) (v : E.State j) :
    ∀ r ∈ E.emit j v, E.tag r = A.worker j := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl
theorem emit_ne (j : A.Job) (v : E.State j) : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this
private theorem tile_inj (n : Index s) :
    Function.Injective (fun r => (⟨n, r⟩:E.Tile)) := by
  intro x y h; cases h; rfl
theorem faithful : Jobs.Faithful A.worker E.tag E.emit where
  tagged := E.emit_tagged
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (E.emit_ne i v)
    have hj : r ∈ E.emit j w := e ▸ hr
    have he := (E.emit_tagged i v r hr).symm.trans (E.emit_tagged j w r hj)
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    have hrows : v.rows = w.rows := Multiset.map_injective (E.tile_inj n) hm
    have hn : v.rows ≠ 0 := by
      intro h
      have := E.emit_ne _ v
      simp [emit, h] at this
    have hb : A.bits ⟨k, n, f⟩ = A.bits ⟨k, n, g⟩ :=
      (Knit.existsUnique_valid v.valid.bal v.valid.roots.le hn).unique v.valid (by
        rw [hrows]; exact w.valid)
    exact congrArg _ (A.bits_inj n hb).2
  inj j v w e := by
    exact Knit.Cfg.ext _ (Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index (congrArg E.tile he)) e)
variable {n : Index s}
private theorem each {x : Terminals n → Bool} {V : Type} [Finite V]
    (f : V → (E.kit n).R)
    (h : (E.kit n).Valid x (Multiset.tab f)) (i : Slots n) (b : Fin (tape s)) :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _
theorem position_sum {x : Terminals n → Bool} {m : Multiset (E.kit n).R}
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    (b : Fin (tape s)) (q : Slots n → Bool → M) :
    (m.map fun r =>
      if E.position ⟨n, r⟩ = some b then
        q (E.slot ⟨n, r⟩) ((E.kit n).bit r) else 0).sum =
      ∑ i, q i (x (terminal n (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab]
  calc
    _ = ∑ a, ∑ i : Slots n, if E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b then
          q i ((E.kit n).bit (f a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single_of_mem (E.slot ⟨n, f a⟩) (Finset.mem_univ _)]
        · simp
        · exact fun i _ hi => ite_eq_right fun e => hi e.1.symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨a, ha, hu⟩ := E.each f h i b
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), ite_eq_left ha]
        · rw [Knit.exposes_tab.mp h.exposes a _ ((E.slot_position ..).mp ha)]
        · exact fun c _ hc => ite_eq_right fun e => hc (hu c e)
theorem anchor_sum (j : A.Job) (v : E.State j)
    {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  refine Eq.trans ?_ (E.position_sum v.valid (first s) (fun i _ => g (j.packets i)))
  change ((v.rows.map (E.decorate j)).map _).sum = _
  rw [Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply, packet, tile, decorate, Anchor]
  split <;> simp_all
abbrev Query (s : Scale) := Fin (tape s) × Bool
abbrev Token (s : Scale) := Index s × Query s
def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt
def address (t : E.Tile) := addressEmb _ (E.slot t)
def vote (z a : Bool) : ℤ := if z = a then 1 else 0
def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)
def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0
private theorem token_jobs (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m)
    (k : Index s) (b : Fin (tape s)) (z : Bool) :
    Jobs.total (fun r => E.token r (k, b, z)) (m.map (E.decorate j)) =
    ∑ i : Slots j.index, if k = addressEmb _ i then
      vote z (x (terminal _ (i, b))) -
      vote z (A.bits j (terminal _ (i, b))) else 0 := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  have ho := E.position_sum h b fun i z' => if k = addressEmb _ i then vote z z' else 0
  have he := E.position_sum h (first s) fun i _ =>
    if k = addressEmb _ i then vote z (A.bits j (terminal _ (i, b))) else 0
  simp only [Multiset.map_tab, Multiset.sum_tab] at ho he
  refine Eq.trans ?_ ((congrArg₂ (· - ·) ho he).trans ?_)
  · rw [← Finset.sum_sub_distrib]
    simp only [jobs_total_apply,
      Multiset.map_tab, Multiset.sum_tab]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [token, ballot, decorate, packet, tile, key, tileBit, Anchor, A.bits_terminal]
    simp only [address]
    by_cases ha : k = addressEmb j.index (E.slot ⟨j.index, f a⟩)
    · by_cases hh : E.position ⟨j.index, f a⟩ = some (first s) <;> simp [ha, hh]; rfl
    · simp [ha]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0
theorem tokens_iff (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) :
    E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  constructor
  · intro hpass
    funext t
    obtain ⟨⟨i, b⟩, rfl⟩ := (terminal _).surjective t
    have := hpass (addressEmb _ i, b, x (terminal _ (i, b)))
    rw [E.token_jobs j h] at this
    simp only [EmbeddingLike.apply_eq_iff_eq] at this
    by_contra hn
    simp [vote, hn] at this
  · intro e
    rintro ⟨k, b, z⟩
    rw [E.token_jobs j h, e]
    simp
def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)
def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)
def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0
theorem root_nonneg (t : E.Tile) : 0 ≤ E.root t := by
  unfold root; split <;> decide
abbrev roots := Jobs.total (fun r => E.root (E.tile r))
abbrev Balanced := Bal (E.socket ∘ E.tile)
variable {V : Type} [Fintype V]
theorem bal_iff (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, Bal, Bal, sockets_tab, sockets_tab,
      ← inBal_map (s := Multiset.tab (onPorts (E.kit n).sock f)) (E.tint n) (fun _ => rfl) ?_,
      Multiset.map_tab]
  · unfold onPorts
    simp only [Function.comp_apply, he]
    rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl
theorem roots_eq (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp only [he]
  simp only [root, ← Finset.sum_filter]
  simp
theorem balanced_emit (j : A.Job) (v : E.State j) : E.Balanced (E.emit j v) := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  exact (E.bal_iff _ f (fun _ => rfl)).mpr h.bal
theorem roots_emit (j : A.Job) (v : E.State j) : E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  rw [E.roots_eq _ f (fun _ => rfl), h.roots, Int.ofNat_one]
abbrev Local := Socket E.Color ⊕ Token s
def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)
def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0
theorem good_iff (m : Multiset E.Row) : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  simp only [Good, Sum.forall, check, Sum.elim_inl, Sum.elim_inr, TokensPass, jobs_total_apply, Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]
theorem good_emit (j : A.Job) (v : E.State j) : E.Good (E.emit j v) :=
  (E.good_iff _).mpr ⟨E.balanced_emit _ _, (E.tokens_iff j v.valid).mpr rfl⟩
theorem decode (w : A.Worker) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag (a) := hp (g a) (Multiset.mem_tab.mpr ⟨a, rfl⟩)
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = ⟨n, r⟩ from by
    intro a
    have he : (E.tile (g a)).1 = n := congrArg Prod.snd (htag a)
    subst n; exact ⟨_, rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩
end Stage
end OAT.Tensor.Diagonal.Recut
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBRows

-- MOD_START OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
noncomputable section
section
noncomputable section
namespace OAT.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [jobs_total_apply,
    Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp [jobs_total_apply, Multiset.sum_tab, Finset.mul_sum, Finset.sum_add_distrib]
namespace Stage
variable {s : Scale} {A : Starter s} (E : Stage A)
def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0
def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0
def fee (t : E.Tile) := (E.kit t.1).charge t.2
def score (t : E.Tile) := (E.kit t.1).wt t.2
def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot
abbrev aggregate := Jobs.aggregate E.emit
variable (p : A.Profile) (v : Jobs.Choices E.State p)
theorem total_post (c : A.Public) :
    Jobs.total (fun r => E.post r c) (E.aggregate p v) = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v j) (fun a => postAt a.1 a.2.val)
theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p v) = (Capsule.volume p : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v j) (fun _ => (1:ℤ))
theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl
theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl
local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance
abbrev Small := Option E.C.D
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)
def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))
def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit
def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))
def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2
theorem small : E.output.SmallB := by
  change volume s * s.B 1 ≤ _
  exact (Nat.le_trans (BoundCore.R_mul s true (volume s) (s.B 1) { n := 1, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (BoundCore.R_mul s true s.N (s.B recutIndex) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (BoundCore.R_of_eq true s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B recutIndex) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 101) - 5) * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.peak_eq' (BoundCore.eq_div (5 * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.gap_eq' (Eq.refl 2) (by norm_num)) (by norm_num))))) (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 1, b := (((10 ^ 200) ^ 5) - ((5 * (((10 ^ 200) ^ 4) * (10 ^ 99))) - 1)), t := 0, c := 1 } { n := 1, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_mul s false s.N (s.B (peak - gap / 10)) { n := 1, b := 0, t := 0, c := 1 } { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 } (BoundCore.R_of_eq false s.N (BoundCore.v s { n := 1, b := 0, t := 0, c := 1 }) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B (peak - gap / 10)) (BoundCore.v s { n := 0, b := (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 99))), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.eq_sub (((10 ^ 101) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 99))) BoundCore.peak_eq' (BoundCore.eq_div (((10 ^ 200) ^ 4) * (10 ^ 99)) BoundCore.gap_eq' (Eq.refl 10) (by norm_num)) (by norm_num)))))))
def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat
theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.publicExt a (x a) c ≤
        (A.publicThreshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      (∀ k, Jobs.total (fun r => E.perKey r k) m ≤ 1) ∧
      ∀ u, Jobs.total (fun r => E.perWorker r u) m ≤ 0 := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl
theorem total_worker (m : Multiset E.Row) (w : A.Worker) (c : E.Local) :
    Jobs.total (fun r => E.perWorker r (w, c)) m =
      Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) := by
  simp only [jobs_total_apply, jobs_fiber_apply, sum_filter_post]
  simp only [perWorker, eq_comm (a := w)]
  congr 2
  funext r; by_cases h : E.tag r = w <;> simp [h]
private theorem roots_fiber (m : Multiset E.Row) (w : A.Worker) :
    E.roots (Jobs.fiber E.tag m w) ≤ Jobs.total (fun r => E.perKey r w.1) m := by
  unfold Stage.roots; simp only [jobs_total_apply, jobs_fiber_apply, sum_filter_post]
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Multiset.map_tab, Multiset.sum_tab, perKey, postAt_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h; subst w; simp [tag]
  · split
    · exact E.root_nonneg _
    · exact le_rfl
theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))
theorem worker_checks (hd : Jobs.Distinct A.worker p) (u : A.Worker × E.Local) :
    Jobs.total (fun r => E.perWorker r u) (E.aggregate p v) ≤ 0 := by
  rcases u with ⟨w, c⟩
  rw [total_worker]
  by_cases h : ∃ j : p, A.worker j.val = w
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd]
    exact E.good_emit _ _ _
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h), map_zero]
private theorem key_job (k : A.Key) (j : A.Job) (t : E.State j) :
    Jobs.total (fun r => E.perKey r k) (E.emit j t) =
      if k = j.key then 1 else 0 := by
  obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab (E.emit j t)
  have hk (a : V) : E.key (f a) = j.key :=
    congrArg Prod.fst (E.emit_tagged j t _ (hf ▸ Multiset.mem_tab.mpr ⟨a, rfl⟩))
  rw [← E.roots_emit j t, ← hf]
  simp only [roots, jobs_total_apply, perKey,
    Multiset.map_tab, Multiset.sum_tab, postAt_apply, hk]
  split <;> simp_all
theorem key_checks :
    (∀ k, Jobs.total (fun r => E.perKey r k) (E.aggregate p v) ≤ 1) ↔
      Jobs.Distinct Capsule.key p := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h _ _ e => h _ rfl e, fun h _ _ _ e f => h (e.symm.trans f)⟩
theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl
theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩
theorem aggregate_size :
    (E.aggregate p v).card = ∑ j : p, (v j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]
theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)
theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  exact ⟨(E.aggregate_size p v).trans_le hs,
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩
theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl
theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (E.localize x)
    (fun p h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _
open Codec
abbrev w (s : Scale) := s.B 30000
abbrev budget (s : Scale) := s.B (10^600)
abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec
abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed
abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))
abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))
abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))
private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast (w s) (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (by exact (Nat.le_trans (BoundCore.R_mul s true (Nat.clog 2 (Nat.card X) + 3) 3 { n := 0, b := 20000, t := 0, c := 2 } { n := 0, b := 0, t := 0, c := 3 } (BoundCore.R_add s true (Nat.clog 2 (Nat.card X)) 3 { n := 0, b := 20000, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (Nat.clog 2 (Nat.card X)) (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) hlen (BoundCore.R_of_eq true (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.v_B s 20000))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 20000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 20000, t := 0, c := 6 } { n := 0, b := 21000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)))))
private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 20000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (Nat.le_trans (BoundCore.L_mul s true (packetLimit s) (2 ^ s.B 10100) { n := 0, b := 10100, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (packetLimit s) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 160)) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 10100, t := 0, c := 1 })) (BoundCore.R_of_eq true (s.B (10 ^ 960)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 160)) })) (BoundCore.eq_L_B s (BoundCore.pow_split 10 960 200 4 160 (((10 ^ 200) ^ 4) * (10 ^ 160)) (Eq.refl true) (by norm_num)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 160)) } { n := 0, b := 10100, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_pow s true 2 (s.B 10100) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 10100, t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B 10100) (BoundCore.v s { n := 0, b := 10100, t := 0, c := 1 }) (BoundCore.v_B s 10100)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 10100, t := 0, c := 2 } { n := 0, b := 20000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B 20000) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 20000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.v_B s 20000)))))
private theorem tile_fast : (tiny E.Tile).Fast (w s) (s.B 21000) :=
  short (short_sigma (fun n => (E.C.tiny n).records))
private theorem tile_len : (tiny E.Tile).len ≤ max 4 (w s) := by
  exact (Nat.le_trans (BoundCore.R_trans true (tiny E.Tile).len (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (tile_fast E).len_le (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_trans false (max 4 (w s)) (w s) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (Nat.le_max_right 4 (w s)) (BoundCore.R_of_eq false (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B s 30000)))))
private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  exact (Nat.le_trans (BoundCore.R_add s true (Nat.card E.C.D) 1 { n := 0, b := 1, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (Nat.card E.C.D) (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) E.C.dim (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1, t := 0, c := 2 } { n := 0, b := 2, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) (BoundCore.v_B s 2))))
private theorem query_card : Fintype.card (Query s) ≤ s.B (10^240) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact (Nat.le_trans (BoundCore.R_mul s true (tape s) 2 { n := 0, b := ((10 ^ 200) * (10 ^ 30)), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true (s.B (10 ^ 230)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 30)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 230 200 1 30 ((10 ^ 200) * (10 ^ 30)) (Eq.refl true) (by norm_num)))) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 30)), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 40)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 240)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 40)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 240 200 1 40 ((10 ^ 200) * (10 ^ 40)) (Eq.refl true) (by norm_num))))))
private theorem widen : width s ≤ w s := by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B 1000) (BoundCore.v s { n := 0, b := 1000, t := 0, c := 1 }) (BoundCore.v_B s 1000)) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000, t := 0, c := 1 } { n := 0, b := 30000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B s 30000))))
private theorem coord_fast : E.coordCodec.Fast (w s) (budget s) := by
  have C : (tiny E.Color).Fast (w s) (s.B 21000) := by
    let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
    exact short (short_sigma (fun n => (E.C.tiny n).alphabet))
  have I : (tiny (Index s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_fin]; exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 960)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 160)) })) (BoundCore.eq_L_B s (BoundCore.pow_split 10 960 200 4 160 (((10 ^ 200) ^ 4) * (10 ^ 160)) (Eq.refl true) (by norm_num)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 200) ^ 4) * (10 ^ 160)) } { n := 0, b := 20000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B 20000) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 20000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.v_B s 20000))))))
  have D : (tiny E.Small).Fast (w s) (s.B 21000) :=
    short (by exact (Nat.le_trans (BoundCore.R_trans true (Nat.card E.Small) (s.B 2) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := 2 })) (small_card E) (BoundCore.R_of_eq true (s.B 2) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := 2 })) (BoundCore.L_B s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := 2 } { n := 0, b := 20000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B 20000) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 20000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.v_B s 20000))))))
  have Q : (tiny (Query s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_eq_fintype_card]; exact (Nat.le_trans (BoundCore.R_trans true (Fintype.card (Query s)) (s.B (10 ^ 240)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := ((10 ^ 200) * (10 ^ 40)) })) query_card (BoundCore.R_of_eq true (s.B (10 ^ 240)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := ((10 ^ 200) * (10 ^ 40)) })) (BoundCore.eq_L_B s (BoundCore.pow_split 10 240 200 1 40 ((10 ^ 200) * (10 ^ 40)) (Eq.refl true) (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := ((10 ^ 200) * (10 ^ 40)) } { n := 0, b := 20000, t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B 20000) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 20000, t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B 20000) (BoundCore.v s { n := 0, b := 20000, t := 0, c := 1 }) (BoundCore.v_B s 20000))))))
  have L := (C.prod C).sum (I.prod Q)
  have K := A.data.key_fast.widen widen
  exact ((A.public_fast.widen widen).sum (D.sum (K.sum ((K.prod I).prod L)))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (3 * (s.B (10 ^ 210) + (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5))) 5 { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 6 } 6 1 (BoundCore.R_mul s true 3 (s.B (10 ^ 210) + (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 2 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B (10 ^ 210)) (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5) { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 210)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 210 200 1 10 ((10 ^ 200) * (10 ^ 10)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 61 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_add s true (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5))) 5 { n := 0, b := (10 ^ 200), t := 0, c := 60 } 60 1 (BoundCore.R_mul s true 3 (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 20 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B 21000) (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 19 (BoundCore.R_trans true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1))) 5 { n := 0, b := (10 ^ 200), t := 0, c := 18 } 18 1 (BoundCore.R_mul s true 3 (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 6 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (fuel s) (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 5 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_add s true (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5)) 1 { n := 0, b := (10 ^ 200), t := 0, c := 4 } 4 1 (BoundCore.R_add s true (fuel s + s.B 21000 + 1) (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) { n := 0, b := (10 ^ 200), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (fuel s + s.B 21000) 1 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s) (s.B 21000) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 19 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_add s true (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1))) 5 { n := 0, b := 21000, t := 0, c := 18 } 18 1 (BoundCore.R_mul s true 3 (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 21000, t := 0, c := 6 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B 21000 + s.B 21000 + 1) (s.B 21000 + s.B 21000 + 1) { n := 0, b := 21000, t := 0, c := 3 } 3 3 (BoundCore.R_add s true (s.B 21000 + s.B 21000) 1 { n := 0, b := 21000, t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B 21000) (s.B 21000) { n := 0, b := 21000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 21000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (s.B 21000 + s.B 21000) 1 { n := 0, b := 21000, t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B 21000) (s.B 21000) { n := 0, b := 21000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 21000, t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := 21000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 19 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 61 } { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.R_of_eq true 5 (BoundCore.v s { n := 0, b := 0, t := 0, c := 5 }) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 5 } { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 7 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 600 200 3 0 ((10 ^ 200) ^ 3) (Eq.refl true) (by norm_num)))))))
private theorem threshold_easy :
    Bit (w s) E.coordCodec.src (budget s) E.output.threshold := by
  exact (((A.data.threshold_easy.widen widen).sumElim (.const (k := 0) _)).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s + 0 + 1 + (0 + (0 + 0 + 1) + 1)) 1 { n := 0, b := (10 ^ 200), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (fuel s + 0 + 1) (0 + (0 + 0 + 1) + 1) { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s + 0) 1 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_add s true (fuel s) 0 { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 0 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 200), t := 0, c := 0 }))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true (0 + (0 + 0 + 1) + 1) (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_add s true (0 + (0 + 0 + 1)) 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_add s true 0 (0 + 0 + 1) { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_add s true (0 + 0) 1 { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_add s true 0 0 { n := 0, b := 0, t := 0, c := 0 } 0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 4 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 600 200 3 0 ((10 ^ 200) ^ 3) (Eq.refl true) (by norm_num)))))))
private theorem row_fast : E.rowCodec.Fast (w s) (budget s) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := w s) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]; exact (Nat.le_trans (BoundCore.R_add s true (fuel s + s.B 21000 + 1 + s.B (10 ^ 225) + 1 + (0 + 1 + 1 + A.packetCodec.len * (0 + 2) + 1)) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 7 } 7 1 (BoundCore.R_add s true (fuel s + s.B 21000 + 1 + s.B (10 ^ 225) + 1) (0 + 1 + 1 + A.packetCodec.len * (0 + 2) + 1) { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 3 } 3 4 (BoundCore.R_add s true (fuel s + s.B 21000 + 1 + s.B (10 ^ 225)) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s + s.B 21000 + 1) (s.B (10 ^ 225)) { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (fuel s + s.B 21000 + 1) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 3 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_add s true (fuel s + s.B 21000) 1 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s) (s.B 21000) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (BoundCore.R_trans true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 225 200 1 25 ((10 ^ 200) * (10 ^ 25)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (0 + 1 + 1 + A.packetCodec.len * (0 + 2)) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (0 + 1 + 1) (A.packetCodec.len * (0 + 2)) { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (0 + 1 + 1) (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_add s true (0 + 1) 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_add s true 0 1 { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true A.packetCodec.len (0 + 2) { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_trans true A.packetCodec.len (s.B (10 ^ 225)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (Starter.packet_fast A).len_le (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 225 200 1 25 ((10 ^ 200) * (10 ^ 25)) (Eq.refl true) (by norm_num))))) (BoundCore.R_add s true 0 2 { n := 0, b := 0, t := 0, c := 0 } 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 25)), t := 0, c := 8 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 600 200 3 0 ((10 ^ 200) ^ 3) (Eq.refl true) (by norm_num))))))
private theorem key_easy {k} : A.data.key.Easy (w s) E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst
private theorem packet_easy {k} : A.packetCodec.Easy (w s) E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd
private theorem tile_easy : (tiny E.Tile).Easy (w s) E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd
private theorem anchor_easy :
    Test (w s) E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor
private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f
private theorem any_amount (f : E.Tile → ℤ) :
    Digits (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f
private theorem post_emits :
    A.publicCodec.Emits (w s) E.rowCodec.src (s.B (10^250)) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (1 + amountFuel s + 0) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (1 + amountFuel s) 0 { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 2 } 2 0 (BoundCore.R_add s true 1 (amountFuel s) { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 220)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 220 200 1 20 ((10 ^ 200) * (10 ^ 20)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 0 }))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))))))
private theorem mix_fast (d : E.C.D) {a : ℤ} (ha : |a| ≤ 1) :
    Digits (w s) E.rowCodec.src (s.B (10^300)) (fun r => E.mix r d a) ∧
      ∀ r, (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
  have hm (r : E.Row) : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (10^260) := by
    have : a.natAbs ≤ 1 := by simpa [← Int.ofNat_le]
    rw [Int.natAbs_mul]
    exact (Nat.le_trans (BoundCore.L_mul s true a.natAbs (E.post r A.hot).natAbs { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 0 } 0 2 (BoundCore.R_trans true a.natAbs (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 0 })) (BoundCore.R_trans true a.natAbs 1 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 })) this (BoundCore.L_lit_hi s 1 0 (Eq.refl true))) (BoundCore.R_two true (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 0 }) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 0 }))) (BoundCore.R_trans true (E.post r A.hot).natAbs (2 ^ (s.B (10 ^ 250) + s.B (10 ^ 250))) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 2 })) (Emits.bound_two (post_emits E) r A.hot) (BoundCore.L_pow s true 2 (s.B (10 ^ 250) + s.B (10 ^ 250)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 2 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_add s true (s.B (10 ^ 250)) (s.B (10 ^ 250)) { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))) (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 260)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 260)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 260 200 1 60 ((10 ^ 200) * (10 ^ 60)) (Eq.refl true) (by norm_num)))))))
  have hf (t : E.Tile) : (E.fee t d).natAbs ≤ 2 ^ s.B 1 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow]
    exact (E.C.tiny _).charge t.2 d
  have h (r) : (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
    refine (Int.natAbs_add_le ..).trans ?_
    exact (Nat.le_trans (BoundCore.R_trans true ((E.fee (E.tile r) d).natAbs + (a * E.post r A.hot).natAbs) (Nat.pow 2 ((BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }).add 1)) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 2 })) (BoundCore.L_add (E.fee (E.tile r) d).natAbs (a * E.post r A.hot).natAbs (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.R_trans true (E.fee (E.tile r) d).natAbs (Nat.pow 2 (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 })) (BoundCore.R_trans true (E.fee (E.tile r) d).natAbs (2 ^ s.B 1) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 })) (hf (E.tile r)) (BoundCore.L_pow s true 2 (s.B 1) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 1, t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s { n := 0, b := 1, t := 0, c := 1 }) (BoundCore.v_B s 1)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true (a * E.post r A.hot).natAbs (2 ^ s.B (10 ^ 260)) (Nat.pow 2 (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 })) (hm r) (BoundCore.L_pow s true 2 (s.B (10 ^ 260)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 260)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 260 200 1 60 ((10 ^ 200) * (10 ^ 60)) (Eq.refl true) (by norm_num))))))) (BoundCore.R_two true ((BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }).add 1) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 2 }) (BoundCore.R_add s true (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) 1 { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } 1 1 (Nat.le_refl (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 })) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 270)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 270)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 270 200 1 70 ((10 ^ 200) * (10 ^ 70)) (Eq.refl true) (by norm_num)))))))
  have hp := E.post_emits.eval (Easy.const (k := 0) A.hot)
  refine ⟨((E.any_amount (E.fee · d)).add
    ((Digits.const (k := 0) a).mul hp _ hm) _ h).mono ?_, h⟩
  exact (Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 270) + 2) (1 + (s.B (10 ^ 260) + 2) * (0 + Emits.evalCost A.publicCodec.len (s.B (10 ^ 250)) 0 + 3 * (s.B (10 ^ 260) + 2)) + 2) { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 2 } { n := 0, b := (2 * ((10 ^ 200) * (10 ^ 60))), t := 0, c := 16 } (BoundCore.R_add s true (s.B (10 ^ 270)) 2 { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 270)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 270 200 1 70 ((10 ^ 200) * (10 ^ 70)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (1 + (s.B (10 ^ 260) + 2) * (0 + Emits.evalCost A.publicCodec.len (s.B (10 ^ 250)) 0 + 3 * (s.B (10 ^ 260) + 2))) 2 { n := 0, b := (2 * ((10 ^ 200) * (10 ^ 60))), t := 0, c := 15 } 15 1 (BoundCore.R_add s true 1 ((s.B (10 ^ 260) + 2) * (0 + Emits.evalCost A.publicCodec.len (s.B (10 ^ 250)) 0 + 3 * (s.B (10 ^ 260) + 2))) { n := 0, b := (2 * ((10 ^ 200) * (10 ^ 60))), t := 0, c := 1 } 1 14 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (2 * ((10 ^ 200) * (10 ^ 60))), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (2 * ((10 ^ 200) * (10 ^ 60))), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true (s.B (10 ^ 260) + 2) (0 + Emits.evalCost A.publicCodec.len (s.B (10 ^ 250)) 0 + 3 * (s.B (10 ^ 260) + 2)) { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 7 } (BoundCore.R_add s true (s.B (10 ^ 260)) 2 { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 260)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 260 200 1 60 ((10 ^ 200) * (10 ^ 60)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (0 + Emits.evalCost A.publicCodec.len (s.B (10 ^ 250)) 0) (3 * (s.B (10 ^ 260) + 2)) { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } 1 6 (BoundCore.R_trans true (0 + Emits.evalCost A.publicCodec.len (s.B (10 ^ 250)) 0) (BoundCore.v s { n := 0, b := (((3 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 12 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.R_add s true 0 (Emits.evalCost A.publicCodec.len (s.B (10 ^ 250)) 0) { n := 0, b := (((3 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 0 } 0 12 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (((3 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (((3 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 0 })) (BoundCore.R_mul s true (s.B (10 ^ 250)) ((s.B (10 ^ 250) + s.B (10 ^ 250) + 2) * (A.publicCodec.len * (0 + s.B (10 ^ 250) + 2) + s.B (10 ^ 250) + 3)) { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } { n := 0, b := (((2 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 12 } (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))) (BoundCore.R_mul s true (s.B (10 ^ 250) + s.B (10 ^ 250) + 2) (A.publicCodec.len * (0 + s.B (10 ^ 250) + 2) + s.B (10 ^ 250) + 3) { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 3 } { n := 0, b := (((1 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 4 } (BoundCore.R_add s true (s.B (10 ^ 250) + s.B (10 ^ 250)) 2 { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.B (10 ^ 250)) (s.B (10 ^ 250)) { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))) (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_add s true (A.publicCodec.len * (0 + s.B (10 ^ 250) + 2) + s.B (10 ^ 250)) 3 { n := 0, b := (((1 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 3 } 3 1 (BoundCore.R_add s true (A.publicCodec.len * (0 + s.B (10 ^ 250) + 2)) (s.B (10 ^ 250)) { n := 0, b := (((1 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 2 } 2 1 (BoundCore.R_mul s true A.publicCodec.len (0 + s.B (10 ^ 250) + 2) { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 2 } (BoundCore.R_trans true A.publicCodec.len (s.B (10 ^ 210)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (Starter.public_fast A).len_le (BoundCore.R_of_eq true (s.B (10 ^ 210)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 10)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 210 200 1 10 ((10 ^ 200) * (10 ^ 10)) (Eq.refl true) (by norm_num))))) (BoundCore.R_add s true (0 + s.B (10 ^ 250)) 2 { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } 1 1 (BoundCore.R_add s true 0 (s.B (10 ^ 250)) { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 0 } 0 1 (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 0 })) (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true)))))) (BoundCore.R_trans true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (((1 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } { n := 0, b := (((1 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true))))) (BoundCore.R_trans true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v s { n := 0, b := (((1 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 }) (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := (((1 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 1 } (Eq.refl true)))))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (((3 * (10 ^ 40)) + 1) * ((10 ^ 200) * (10 ^ 10))), t := 0, c := 12 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_mul s true 3 (s.B (10 ^ 260) + 2) { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 2 } (BoundCore.R_of_eq true 3 (BoundCore.v s { n := 0, b := 0, t := 0, c := 3 }) (BoundCore.v_lit s 3)) (BoundCore.R_add s true (s.B (10 ^ 260)) 2 { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 260)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 260 200 1 60 ((10 ^ 200) * (10 ^ 60)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (Eq.refl true))))))))) (BoundCore.R_trans true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (2 * ((10 ^ 200) * (10 ^ 60))), t := 0, c := 1 }) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := (2 * ((10 ^ 200) * (10 ^ 60))), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10000000002 * ((10 ^ 200) * (10 ^ 60))), t := 0, c := 32 } { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 300)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 300 200 1 100 ((10 ^ 200) * (10 ^ 100)) (Eq.refl true) (by norm_num))))))
private theorem tax_emits :
    (tiny E.Small).Emits (w s) E.rowCodec.src (s.B (10^300)) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d (E.C.slope d)).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d (E.C.slope d)).2 r).trans (by exact (Nat.le_trans (BoundCore.L_pow s true 2 (s.B (10 ^ 270)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 270)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 270 200 1 70 ((10 ^ 200) * (10 ^ 70)) (Eq.refl true) (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 300)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 300)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 300 200 1 100 ((10 ^ 200) * (10 ^ 100)) (Eq.refl true) (by norm_num))))))))
  · rw [← Nat.card_eq_fintype_card]; exact (Nat.le_trans (BoundCore.R_trans true (Nat.card E.Small) (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) (small_card E) (BoundCore.R_of_eq true (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) (BoundCore.v_B s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 2, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 300)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 300 200 1 100 ((10 ^ 200) * (10 ^ 100)) (Eq.refl true) (by norm_num))))))
private theorem key_emits :
    A.data.key.Emits (w s) E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide
private theorem ballot_emits :
    (tiny (Query s)).Emits (w s) E.rowCodec.src (s.B (10^250)) E.ballot := by
  refine .dense ?_ ?_ (by exact (Nat.le_trans (BoundCore.R_trans true (Fintype.card (Query s)) (s.B (10 ^ 240)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 40)), t := 0, c := 1 }) query_card (BoundCore.R_of_eq true (s.B (10 ^ 240)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 40)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 240 200 1 40 ((10 ^ 200) * (10 ^ 40)) (Eq.refl true) (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 40)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))))))
  · intro q
    have hw := A.word_easy (E.key_easy (k := 0)) E.packet_easy q.1
    let f (p : E.Tile × Bool) :=
      (if E.position p.1 = some q.1 then vote q.2 (E.tileBit p.1) else 0)
        - if E.Anchor p.1 then vote q.2 p.2 else 0
    refine ((E.tile_easy.prod (easy_bool_iff.mpr hw)).gate_digits ?_ f).mono ?_
    · rw [len_prod, len_bool]; exact (Nat.le_trans (BoundCore.R_add s true (tiny E.Tile).len 1 { n := 0, b := 21000, t := 0, c := 1 } 1 1 (BoundCore.R_trans true (tiny E.Tile).len (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (tile_fast E).len_le (BoundCore.R_of_eq true (s.B 21000) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.v_B s 21000))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := 21000, t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := 21000, t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 21000, t := 0, c := 2 } { n := 0, b := 30000, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_trans false (max 4 (w s)) (w s) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (Nat.le_max_right 4 (w s)) (BoundCore.R_of_eq false (s.B 30000) (BoundCore.v s { n := 0, b := 30000, t := 0, c := 1 }) (BoundCore.v_B s 30000)))))
    · rw [Nat.mul_zero]; exact (Nat.le_trans (BoundCore.R_add s true 0 1 { n := 0, b := 0, t := 0, c := 0 } 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num))))))
  · intro r q
    refine le_trans ?_ (Nat.one_le_pow _ _ (by decide))
    unfold ballot vote
    split_ifs <;> decide
private theorem token_emits :
    ((tiny (Index s)).prod (tiny (Query s))).Emits
      (w s) E.rowCodec.src (s.B (10^250)) E.token := by
  apply (E.ballot_emits.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all
private theorem check_emits :
    E.localCodec.Emits (w s) E.rowCodec.src (s.B (10^260)) E.check := by
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  exact (Nat.le_trans (BoundCore.R_add s true (4 * (1 + 1)) (s.B (10 ^ 250)) { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (4 * (1 + 1)) (BoundCore.v s { n := 0, b := 0, t := 0, c := 8 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.R_mul s true 4 (1 + 1) { n := 0, b := 0, t := 0, c := 4 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true 4 (BoundCore.v s { n := 0, b := 0, t := 0, c := 4 }) (BoundCore.v_lit s 4)) (BoundCore.R_add s true 1 1 { n := 0, b := 0, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 8 } { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 260)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 260 200 1 60 ((10 ^ 200) * (10 ^ 60)) (Eq.refl true) (by norm_num))))))
private theorem worker_emits :
    ((workerCodec A).prod E.localCodec).Emits (w s) E.rowCodec.src (s.B (10^260)) E.perWorker := by
  apply (E.check_emits.tag (u := E.tag)
    ((E.key_easy.prod (E.any_tile Sigma.fst)).mono (s.B_pos _))).congr
  intro r u
  unfold perWorker
  split <;> simp_all
private theorem charge_emits :
    E.coordCodec.Emits (w s) E.rowCodec.src (budget s) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.worker_emits))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 250)) (s.B (10 ^ 300) + (1 + s.B (10 ^ 260))) { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 } 1 2 (BoundCore.R_trans true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 250)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 250 200 1 50 ((10 ^ 200) * (10 ^ 50)) (Eq.refl true) (by norm_num)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 50)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_add s true (s.B (10 ^ 300)) (1 + s.B (10 ^ 260)) { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 300)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 300 200 1 100 ((10 ^ 200) * (10 ^ 100)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true (1 + s.B (10 ^ 260)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 2 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.R_add s true 1 (s.B (10 ^ 260)) { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 260)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 260 200 1 60 ((10 ^ 200) * (10 ^ 60)) (Eq.refl true) (by norm_num))))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 60)), t := 0, c := 2 } { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 } (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 600 200 3 0 ((10 ^ 200) ^ 3) (Eq.refl true) (by norm_num)))))))
private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits (w s) (Soup.inputCodec s).src (s.B (10^220)) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits (w s) (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by rw [← Nat.card_eq_fintype_card]; exact (Nat.le_trans (BoundCore.R_trans true (Nat.card X) (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) hc (BoundCore.R_of_eq true (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) (BoundCore.v_B s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 2, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]; exact (Nat.le_trans (BoundCore.R_add s true (s.L * (0 + 2) + s.B (10 ^ 200) + 0) 1 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (s.L * (0 + 2) + s.B (10 ^ 200)) 0 { n := 0, b := (10 ^ 200), t := 0, c := 2 } 2 0 (BoundCore.R_add s true (s.L * (0 + 2)) (s.B (10 ^ 200)) { n := 0, b := (10 ^ 200), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (s.L * (0 + 2)) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_mul s true s.L (0 + 2) { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 }) (BoundCore.v_B s 1000000)) (BoundCore.R_add s true 0 2 { n := 0, b := 0, t := 0, c := 0 } 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200)))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := (10 ^ 200), t := 0, c := 0 }))) (BoundCore.R_trans true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 220)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 220 200 1 20 ((10 ^ 200) * (10 ^ 20)) (Eq.refl true) (by norm_num))))))
private theorem ext_emits :
    E.coordCodec.Emits (w s) (Soup.inputCodec s).src (budget s)
      (fun p => E.output.extCharge p.1 p.2) := by
  have hp (x) : (A.offsets x).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases x with (_ | (_ | _))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (Nat.le_trans (BoundCore.R_trans true A.cap (s.N * s.B (peak + 10 ^ 20)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) A.small.cap (BoundCore.L_mul s true s.N (s.B (peak + 10 ^ 20)) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_trans true (s.B (peak + 10 ^ 20)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.R_of_eq true (s.B (peak + 10 ^ 20)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)) })) (BoundCore.eq_L_B s (BoundCore.eq_add (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)) BoundCore.peak_eq' (Eq.refl (10 ^ 20)) (by norm_num)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((1 * (((10 ^ 200) ^ 4) * (10 ^ 180))) + 1) * (10 ^ 20)) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 200)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (Nat.le_trans (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 200)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
    · exact Nat.zero_le _
  have hd (d) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rw [offset, Int.natAbs_neg]
    cases d with
    | none =>
      rw [Option.elim_none, Int.natAbs_natCast]; exact (Nat.le_trans (BoundCore.L_mul s true 3 (s.N * s.B (peak - gap)) { n := 0, b := 1000000, t := 0, c := 1 } 1 2 (BoundCore.R_trans true 3 (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_lit_hi s 3 2 (Eq.refl true)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 2 } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))) (BoundCore.L_mul s true s.N (s.B (peak - gap)) { n := 0, b := 1000000, t := 0, c := 1 } 1 1 (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_trans true (s.B (peak - gap)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))) })) (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.R_of_eq true (s.B (peak - gap)) (Nat.pow 2 (BoundCore.v s { n := 0, b := 0, t := 1, c := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))) })) (BoundCore.eq_L_B s (BoundCore.eq_sub (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))) BoundCore.peak_eq' BoundCore.gap_eq' (by norm_num)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 1, c := (((10 ^ 100) - 1) * (((10 ^ 200) ^ 4) * (10 ^ 100))) } { n := 0, b := 1000000, t := 0, c := 1 } (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 3 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 200)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))))))
    | some d =>
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans (by exact (Nat.le_trans (BoundCore.L_pow s true s.N 2 { n := 0, b := 1000000, t := 0, c := 1 } { n := 0, b := 0, t := 0, c := 2 } (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 1 })) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := 1000000, t := 0, c := 2 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 200)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := (10 ^ 200), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200)))))))
  have hc : Nat.card Extra ≤ s.B 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
    exact (Nat.le_trans (BoundCore.R_add s true 2 1 { n := 0, b := 0, t := 0, c := 2 } 2 1 (BoundCore.R_of_eq true 2 (BoundCore.v s { n := 0, b := 0, t := 0, c := 2 }) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true 1 (BoundCore.v s { n := 0, b := 0, t := 0, c := 1 }) (BoundCore.v_lit s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := 0, t := 0, c := 3 } { n := 0, b := 2, t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B 2) (BoundCore.v s { n := 0, b := 2, t := 0, c := 1 }) (BoundCore.v_B s 2))))
  exact (((A.data.ext_emits.widen widen).sumElim (once_emits _ hp hc)).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono
    (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s + s.B (10 ^ 220)) (s.B (10 ^ 220) + 0) { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 2 } 2 1 (BoundCore.R_add s true (fuel s) (s.B (10 ^ 220)) { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } 1 1 (BoundCore.R_trans true (fuel s) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.R_of_eq true (s.B (10 ^ 220)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 220 200 1 20 ((10 ^ 200) * (10 ^ 20)) (Eq.refl true) (by norm_num))))) (BoundCore.R_add s true (s.B (10 ^ 220)) 0 { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 } 1 0 (BoundCore.R_of_eq true (s.B (10 ^ 220)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 220 200 1 20 ((10 ^ 200) * (10 ^ 20)) (Eq.refl true) (by norm_num)))) (BoundCore.R_trans true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 0 }) (BoundCore.R_of_eq true 0 (BoundCore.v s { n := 0, b := 0, t := 0, c := 0 }) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s { n := 0, b := 0, t := 0, c := 0 } { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 0 })))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 20)), t := 0, c := 3 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 600 200 3 0 ((10 ^ 200) ^ 3) (Eq.refl true) (by norm_num)))))))
theorem fast : E.output.FastB := by
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s { n := 0, b := (10 ^ 200), t := 0, c := 1 }) (BoundCore.v_B s (10 ^ 200))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := (10 ^ 200), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 600 200 3 0 ((10 ^ 200) ^ 3) (Eq.refl true) (by norm_num)))))))
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := (hs r).trans (by exact (Nat.le_trans (BoundCore.L_pow s true 2 (s.B (10 ^ 270)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 } (BoundCore.L_lit_hi s 2 1 (Eq.refl true)) (BoundCore.R_of_eq true (s.B (10 ^ 270)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 270 200 1 70 ((10 ^ 200) * (10 ^ 70)) (Eq.refl true) (by norm_num))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 70)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true)))) (BoundCore.L_pow s false 2 (s.B (10 ^ 600)) { n := 0, b := 0, t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (BoundCore.L_lit_lo s 2 1 (Eq.refl true)) (BoundCore.R_of_eq false (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 600 200 3 0 ((10 ^ 200) ^ 3) (Eq.refl true) (by norm_num))))))))
    exp_easy := he.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 300)) (BoundCore.v s { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 300 200 1 100 ((10 ^ 200) * (10 ^ 100)) (Eq.refl true) (by norm_num)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s { n := 0, b := ((10 ^ 200) * (10 ^ 100)), t := 0, c := 1 } { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 } (Eq.refl true))) (BoundCore.R_of_eq false (s.B (10 ^ 600)) (BoundCore.v s { n := 0, b := ((10 ^ 200) ^ 3), t := 0, c := 1 }) (BoundCore.eq_B s (BoundCore.pow_split 10 600 200 3 0 ((10 ^ 200) ^ 3) (Eq.refl true) (by norm_num)))))))
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩
end Stage
theorem stepFlavor : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨T, hT⟩ := Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A small ⟨f⟩
  obtain ⟨E⟩ := hT s hs ⟨A, small, f⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x
end OAT.Tensor.Diagonal.Recut
namespace OAT.Tensor.Diagonal.Recut
theorem assemblyStep :
    CompressionImpliesPhaseB := stepFlavor
end OAT.Tensor.Diagonal.Recut
end
end
end
-- MOD_END OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput


theorem OMA.solution : OMA.R_mo_468790_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro hsg
  have : OAT.Tensor.Diagonal.SparseGenus := hsg
  have : OAT.Tensor.Diagonal.Graded.Numeric := OAT.Tensor.Diagonal.Graded.Numeric.assemblyStep
  have : OAT.Tensor.Diagonal.HasMeso := OAT.Tensor.Diagonal.HasMeso.assemblyStep
  exact ⟨OAT.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep,
         OAT.Tensor.Diagonal.Recut.assemblyStep⟩
