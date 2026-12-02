import OMAStatements.S_oeis_a371916

namespace OMA.DecimalTetranacciCensus
open OMA.S_oeis_a371916

/-- A deterministic orbit cannot have a repeated state in a prefix ending at a
    state that occurs only once, even if only selected full states were retained. -/
theorem marker_certifies_prefix {α : Type*} (F : α → α) (S : ℕ → α)
    (update : ∀ i, S (i+1)=F (S i)) (marked : α → Prop) (t : ℕ)
    (endpoint : marked (S t)) (unique : ∀ i<t, marked (S i) → S i ≠ S t) :
    ∀ i j : ℕ, i < j → j ≤ t → S i ≠ S j := by
  intro i j ij jt eq
  have shift (d : ℕ) : S (i+d) = S (j+d) := by
    induction d with
    | zero => simpa
    | succ d ih =>
      simpa only [←Nat.add_assoc,update] using congrArg F ih
  have same := shift (t-j)
  rw [show j+(t-j)=t by omega] at same
  exact unique (i+(t-j)) (by omega) (by rwa [same]) same

def window (n : ℕ) (k : Fin 4) := a (n+k.val)

/-- A unique full window at t yields an upper-tested prefix for every proposed
    preperiod and period of the scalar sequence. -/
theorem periodic_bound (marked : (Fin 4 → ℕ) → Prop) (s P t : ℕ) (p : 0 < P)
    (periodic : ∀ n : ℕ, s ≤ n → a (n+P)=a n)
    (endpoint : marked (window t))
    (unique : ∀ i<t, marked (window i) → window i ≠ window t) : t < s+P := by
  by_contra! h
  have same : window (t-P)=window t := by
    funext k
    unfold window
    have e := periodic (t-P+k.val) (by omega)
    rw [show t-P+k.val+P=t+k.val by omega] at e
    exact e.symm
  exact unique (t-P) (by omega) (by rwa [same]) same

end OMA.DecimalTetranacciCensus