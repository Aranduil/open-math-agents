import OMAStatements.S_mo_303562
import Mathlib.Data.Set.Insert

open OMA.S_mo_303562

namespace Prenex

abbrev NEnv := ℕ → ℕ
abbrev SEnv := ℕ → Set ℕ

variable {M : Set (Set ℕ)} {a b : Formula}

def Rep (M : Set (Set ℕ)) (P : NEnv → SEnv → Prop) : Prop :=
  ∃ c, IsAnalytical c ∧ ∀ n s, eval M c n s ↔ P n s

lemma renameArith (M : Set (Set ℕ)) (ha : IsArithmetical a) (r : ℕ → ℕ) :
    ∃ c, IsArithmetical c ∧ ∀ n s, eval M c n s ↔ eval M a n (s ∘ r) := by
  induction ha with
  | eq t u => exact ⟨_, .eq t u, fun _ _ => Iff.rfl⟩
  | mem t i => exact ⟨_, .mem t (r i), fun _ _ => Iff.rfl⟩
  | neg _ ih =>
    obtain ⟨c, hc, e⟩ := ih
    exact ⟨_, .neg hc, fun n s => not_congr (e n s)⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨c, hc, e⟩ := ih₁
    obtain ⟨d, hd, f⟩ := ih₂
    exact ⟨_, .and hc hd, fun n s => and_congr (e n s) (f n s)⟩
  | exNat _ ih =>
    obtain ⟨c, hc, e⟩ := ih
    exact ⟨_, .exNat hc, fun n s => exists_congr fun k => e (consEnv k n) s⟩

lemma negate (M : Set (Set ℕ)) (ha : IsAnalytical a) :
    Rep M (fun n s => ¬eval M a n s) := by
  induction ha with
  | arith h => exact ⟨_, .arith (.neg h), fun _ _ => Iff.rfl⟩
  | exSet _ ih =>
    obtain ⟨c, hc, e⟩ := ih
    exact ⟨_, .allSet hc, fun n s => by simp only [eval, e, not_exists, not_and]⟩
  | allSet _ ih =>
    obtain ⟨c, hc, e⟩ := ih
    exact ⟨_, .exSet hc, fun n s => by simp only [eval, e, not_forall, exists_prop]⟩

def lift (r : ℕ → ℕ) := consEnv 0 (Nat.succ ∘ r)

lemma lift_eq (r : ℕ → ℕ) (s : SEnv) (t : Set ℕ) :
    consEnv t s ∘ lift r = consEnv t (s ∘ r) := by
  funext k
  cases k <;> rfl

lemma drop_eq (r : ℕ → ℕ) (s : SEnv) (t : Set ℕ) :
    consEnv t s ∘ Nat.succ ∘ r = s ∘ r := rfl

lemma joinAux (hM : ∀ k : ℕ, ({k} : Set ℕ) ∈ M) (ha : IsAnalytical a)
    (base : ∀ c, IsArithmetical c → ∀ p r : ℕ → ℕ,
      Rep M (fun n s => eval M c n (s ∘ p) ∧ eval M b n (s ∘ r))) (p r : ℕ → ℕ) :
    Rep M (fun n s => eval M a n (s ∘ p) ∧ eval M b n (s ∘ r)) := by
  induction ha generalizing p r with
  | arith h => exact base _ h p r
  | exSet _ ih =>
    obtain ⟨c, hc, e⟩ := ih (lift p) (Nat.succ ∘ r)
    refine ⟨_, .exSet hc, fun n s => ?_⟩
    simp only [eval, e, lift_eq, drop_eq, ← and_assoc, exists_and_right]
  | allSet _ ih =>
    obtain ⟨c, hc, e⟩ := ih (lift p) (Nat.succ ∘ r)
    refine ⟨_, .allSet hc, fun n s => ?_⟩
    simp only [eval, e, lift_eq]
    exact ⟨fun h => ⟨fun t ht => (h t ht).1, (h _ (hM 0)).2⟩,
      fun h t ht => ⟨h.1 t ht, h.2⟩⟩

lemma join (hM : ∀ k : ℕ, ({k} : Set ℕ) ∈ M) (ha : IsAnalytical a)
    (hb : IsAnalytical b) : Rep M (fun n s => eval M a n s ∧ eval M b n s) := by
  refine joinAux (b := b) hM ha ?_ id id
  intro c hc p r
  rw [show (fun (n : NEnv) (s : SEnv) => eval M c n (s ∘ p) ∧ eval M b n (s ∘ r)) =
      (fun n s => eval M b n (s ∘ r) ∧ eval M c n (s ∘ p)) from
    funext fun _ => funext fun _ => propext and_comm]
  refine joinAux (b := c) hM hb ?_ r p
  intro d hd u v
  obtain ⟨x, hx, e⟩ := renameArith M hd u
  obtain ⟨y, hy, f⟩ := renameArith M hc v
  exact ⟨_, .arith (.and hx hy), fun n s => and_congr (e n s) (f n s)⟩

def single (i : ℕ) : Formula :=
  .and (.mem (.var 0) i)
    (.neg (.exNat (.and (.mem (.var 0) i) (.neg (.eq (.var 0) (.var 1))))))

lemma single_arith (i : ℕ) : IsArithmetical (single i) :=
  .and (.mem _ _) (.neg (.exNat (.and (.mem _ _) (.neg (.eq _ _)))))

lemma single_eval (M : Set (Set ℕ)) (i k : ℕ) (n : NEnv) (s : SEnv) :
    eval M (single i) (consEnv k n) s ↔ s i = {k} := by
  change (k ∈ s i ∧ ¬∃ j, j ∈ s i ∧ ¬j = k) ↔ _
  constructor
  · rintro ⟨hk, h⟩
    apply Set.ext
    intro j
    rw [Set.mem_singleton_iff]
    exact ⟨fun hj => Classical.byContradiction fun ne => h ⟨j, hj, ne⟩,
      fun e => e.symm ▸ hk⟩
  · intro h
    simp [h]

lemma guardedAll (hM : ∀ k : ℕ, ({k} : Set ℕ) ∈ M) (S : Set ℕ)
    (P : ℕ → Set ℕ → Prop) :
    (∀ t ∈ M, ∃ k, S = {k} ∧ P k t) ↔ ∃ k, S = {k} ∧ ∀ t ∈ M, P k t := by
  constructor
  · intro h
    obtain ⟨k, hk, _⟩ := h _ (hM 0)
    refine ⟨k, hk, fun t ht => ?_⟩
    obtain ⟨j, hj, hjt⟩ := h t ht
    exact Set.singleton_injective (hj.symm.trans hk) ▸ hjt
  · rintro ⟨k, hk, h⟩ t ht
    exact ⟨k, hk, h t ht⟩

lemma guarded (hM : ∀ k : ℕ, ({k} : Set ℕ) ∈ M) (ha : IsAnalytical a)
    (i : ℕ) (r : ℕ → ℕ) :
    Rep M (fun n s => ∃ k, s i = {k} ∧ eval M a (consEnv k n) (s ∘ r)) := by
  induction ha generalizing i r with
  | arith h =>
    obtain ⟨c, hc, e⟩ := renameArith M h r
    refine ⟨_, .arith (.exNat (.and (single_arith i) hc)), fun n s => ?_⟩
    exact exists_congr fun k => and_congr (single_eval M i k n s) (e _ _)
  | exSet _ ih =>
    obtain ⟨c, hc, e⟩ := ih (i + 1) (lift r)
    refine ⟨_, .exSet hc, fun n s => ?_⟩
    simp only [eval, e, lift_eq, consEnv]
    constructor
    · rintro ⟨t, ht, k, hk, h⟩
      exact ⟨k, hk, t, ht, h⟩
    · rintro ⟨k, hk, t, ht, h⟩
      exact ⟨t, ht, k, hk, h⟩
  | allSet _ ih =>
    obtain ⟨c, hc, e⟩ := ih (i + 1) (lift r)
    refine ⟨_, .allSet hc, fun n s => ?_⟩
    simp only [eval, e, lift_eq, consEnv]
    apply guardedAll hM

lemma project (hM : ∀ k : ℕ, ({k} : Set ℕ) ∈ M) (ha : IsAnalytical a) :
    Rep M (fun n s => ∃ k, eval M a (consEnv k n) s) := by
  obtain ⟨c, hc, e⟩ := guarded hM ha 0 Nat.succ
  refine ⟨_, .exSet hc, fun n s => ?_⟩
  simp only [eval, e, consEnv]
  constructor
  · rintro ⟨t, _, k, _, h⟩
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    exact ⟨{k}, hM k, k, rfl, h⟩

lemma translate (hM : ∀ k : ℕ, ({k} : Set ℕ) ∈ M) (a : Formula) :
    Rep M (eval M a) := by
  induction a with
  | eq t u => exact ⟨_, .arith (.eq t u), fun _ _ => Iff.rfl⟩
  | mem t i => exact ⟨_, .arith (.mem t i), fun _ _ => Iff.rfl⟩
  | neg _ ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨d, hd, f⟩ := negate M hc
    exact ⟨d, hd, fun n s => (f n s).trans (not_congr (e n s))⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨c, hc, e⟩ := ih₁
    obtain ⟨d, hd, f⟩ := ih₂
    obtain ⟨x, hx, g⟩ := join hM hc hd
    exact ⟨x, hx, fun n s => (g n s).trans (and_congr (e n s) (f n s))⟩
  | exNat _ ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨d, hd, f⟩ := project hM hc
    exact ⟨d, hd, fun n s => (f n s).trans (exists_congr fun k => e (consEnv k n) s)⟩
  | exSet _ ih =>
    obtain ⟨c, hc, e⟩ := ih
    exact ⟨_, .exSet hc, fun n s => by simp only [eval, e]⟩
  | allSet _ ih =>
    obtain ⟨c, hc, e⟩ := ih
    exact ⟨_, .allSet hc, fun n s => by simp only [eval, e]⟩

end Prenex

theorem OMA.solution : type_of% @OMA.S_mo_303562.main := by
  intro M hM
  constructor
  · intro a
    obtain ⟨c, hc, e⟩ := Prenex.translate hM a
    exact ⟨c, hc, fun n s _ => (e n s).symm⟩
  · intro comp a _ n s hs
    obtain ⟨c, hc, e⟩ := Prenex.translate hM a
    have eq : {k | eval M a (consEnv k n) s} = {k | eval M c (consEnv k n) s} :=
      Set.ext fun k => (e (consEnv k n) s).symm
    rw [eq]
    exact comp c hc n s hs
