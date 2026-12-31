import OMAReductions.R_mo_515117_R2_H2_R1

-- Credit: @retiredrats
-- A six-stage subset-sum check, restricted to 25 starting primes.
namespace SixCheck515

def starts : List ℕ :=
  [11,101,191,821,1481,1871,2081,3251,3461,5651,9431,13001,15641,15731,16061,18041,
   18911,19421,21011,22271,25301,31721,34841,43781,51341]

def pool := starts.flatMap fun p => [p,p+2,p+6,p+8]

def sums : List ℕ → ℕ → ℕ :=
  List.rec (fun _ => 1) (fun x _ recu cap =>
    Nat.casesOn cap 1 (fun k => (recu (k+1)) ||| (recu k <<< x)))

def want (d : ℕ) :=
  if 59 ≤ d ∧ (30*d+22)%7 ∈ ({4,5,6,0,1} : Finset ℕ) then
    (325 : ℕ) <<< (30*d+22)
  else 0

def targets : ℕ → ℕ := Nat.rec 0 (fun d prev => prev ||| want d)

def block : ℕ → ℕ → ℕ :=
  Nat.rec (fun a => a + 1) (fun k recu a => recu a * recu (a + 2^k))

theorem dvdBlock (k a d : ℕ) (hl : a < d) (hu : d ≤ a + 2^k) : d ∣ block k a := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hu
    have : d = a+1 := by omega
    rw [this]
    exact dvd_refl _
  | succ k ih =>
    change d ∣ block k a * block k (a + 2^k)
    rw [pow_succ] at hu
    by_cases h : d ≤ a + 2^k
    · exact dvd_mul_of_dvd_left (ih a hl h) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

def depth (n : ℕ) :=
  if n < 64 then 3 else if n < 4096 then 6 else 8

def checkP (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 2^(depth p) * 2^(depth p) ∧ Nat.gcd p (block (depth p) 0) = 1)

theorem checkedPrime (p : ℕ) (h : checkP p = true) : p.Prime := by
  unfold checkP at h
  rw [decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hl hu hd
  have hv : d ≤ 2^(depth p) := by
    have hp := (Nat.le_sqrt.mp hu).trans h.2.1
    by_contra hn
    exact (not_lt.mpr hp) (Nat.mul_self_lt_mul_self (by omega))
  exact Nat.not_coprime_of_dvd_of_dvd hl hd (dvdBlock (depth p) 0 d (by omega) (by omega)) h.2.2

def ok (p : ℕ) :=
  decide (11 ≤ p) && checkP p && checkP (p+2) && checkP (p+6) && checkP (p+8)

theorem primes (p : ℕ) (h : p ∈ starts) :
    11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime := by
  have test : starts.all ok = true := by decide +kernel
  have e := List.all_eq_true.mp test p h
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at e
  exact ⟨e.1.1.1.1, checkedPrime _ e.1.1.1.2, checkedPrime _ e.1.1.2,
    checkedPrime _ e.1.2, checkedPrime _ e.2⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem checked :
    pool.Nodup ∧ (sums pool 6 &&& targets 1786) = targets 1786 := by decide +kernel

theorem readTarget (d s : ℕ) (hl : 59 ≤ d)
    (hd : (30*d+22)%7 ∈ ({4,5,6,0,1} : Finset ℕ)) (hs : s ∈ ({0,2,6,8} : Finset ℕ))
    (k : ℕ) (hu : d < k) : (targets k).testBit (30*d+22+s) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (targets k ||| want k).testBit _ = true
    rw [Nat.testBit_lor,Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with h|rfl
    · exact Or.inl (ih h)
    right
    rw [want, if_pos ⟨hl,hd⟩, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, Nat.add_sub_cancel_left]
    refine ⟨by omega, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> decide

theorem zeroBit (n : ℕ) (h : (1:ℕ).testBit n = true) : n = 0 := by
  change ((2:ℕ)^0).testBit n = true at h
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  exact h.symm

theorem readSum (L : List ℕ) (nod : L.Nodup) (k n : ℕ) (h : (sums L k).testBit n = true) :
    ∃ T : Finset ℕ, T.card ≤ k ∧ (∀ t ∈ T, t ∈ L) ∧ ∑ t ∈ T, t = n := by
  induction L generalizing k n with
  | nil =>
    have e := zeroBit n h
    exact ⟨∅, by simp, by simp, by simp [e]⟩
  | cons a L ih =>
    rcases k with _|k
    · have e := zeroBit n h
      exact ⟨∅, by simp, by simp, by simp [e]⟩
    rw [List.nodup_cons] at nod
    change (sums L (k+1) ||| (sums L k <<< a)).testBit n = true at h
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h|⟨l,e⟩
    · obtain ⟨T,b,g,s⟩ := ih nod.2 _ _ h
      exact ⟨T,b,fun t ht => List.mem_cons_of_mem a (g t ht),s⟩
    obtain ⟨T,b,g,s⟩ := ih nod.2 _ _ e
    have na : a ∉ T := fun hm => nod.1 (g a hm)
    refine ⟨insert a T, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem na]
      omega
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (g t ht)
    · rw [Finset.sum_insert na, s]
      omega

end SixCheck515
open SixCheck515

theorem OMA.solution : OMA.R_mo_515117_R2_H2_R1.H2 := by
  intro Q hQ d hl hu hd s hs
  have h := readTarget d s hl hd hs _ hu
  rw [← checked.2, Nat.testBit_land, Bool.and_eq_true] at h
  obtain ⟨T,c,g,e⟩ := readSum pool checked.1 _ _ h.1
  refine ⟨T,c,?_,e⟩
  intro t ht
  have m := g t ht
  rw [pool, List.mem_flatMap] at m
  obtain ⟨p,mp,mt⟩ := m
  obtain ⟨l,p₀,p₂,p₆,p₈⟩ := primes p mp
  exact (hQ t).mpr ⟨p,l,p₀,p₂,p₆,p₈,by simpa using mt⟩
