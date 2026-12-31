import OMAReductions.R_oeis_a257331_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A257331

namespace OMA.R_oeis_a257331_R1_H2_R1
open OMA.S_oeis_a257331 Finset

/-!
# Prime powers on the four arms

A value missing forever must have an incompatible older neighbor at every
sufficiently late stage. In particular all sufficiently late entries must
fail to be multiples of that value. This would be impossible for a power of
a prime p. Once multiples of p cease, a remote corner sees none of them.
-/

theorem root (n i : ℕ) (hi : i < 2*n+1) : Nat.sqrt (n^2+i) = n := by
  have a := Nat.sqrt_le (n^2+i)
  have b := Nat.lt_succ_sqrt (n^2+i)
  apply le_antisymm
  · by_contra! larger
    have u : n+1 ≤ Nat.sqrt (n^2+i) := larger
    nlinarith [Nat.mul_self_le_mul_self u]
  · by_contra! smaller
    have u : (Nat.sqrt (n^2+i)).succ ≤ n := smaller
    nlinarith [Nat.mul_self_le_mul_self u]

theorem segment (n i : ℕ) (hi : i ≤ 2*n+1) :
    basePosition (n^2+i) =
      let u := basePosition (n^2)
      match n%4 with
      | 0 => (u.1+i,u.2)
      | 1 => (u.1,u.2-i)
      | 2 => (u.1-i,u.2)
      | _ => (u.1,u.2+i) := by
  induction i with
  | zero =>
    have r : n%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases e : n%4 <;> simp
  | succ i ih =>
    rw [show n^2+i.succ = n^2+i+1 by omega,basePosition,root n i hi,ih (by omega)]
    have r : n%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases e : n%4 <;> simp <;> ring

theorem corner (t : ℕ) :
    basePosition ((4*t)^2) = (-4*(t:ℤ),4*(t:ℤ)) := by
  have step (k : ℕ) := segment k (2*k+1) le_rfl
  have turn (k : ℕ) :
      basePosition ((k+1)^2) =
        let u := basePosition (k^2)
        match k%4 with
        | 0 => (u.1+↑(2*k+1),u.2)
        | 1 => (u.1,u.2-↑(2*k+1))
        | 2 => (u.1-↑(2*k+1),u.2)
        | _ => (u.1,u.2+↑(2*k+1)) := by
    rw [show (k+1)^2 = k^2 + (2*k+1) by ring]
    exact step k
  induction t with
  | zero => simp [basePosition]
  | succ t ih =>
    rw [show 4*t.succ = 4*t+1+1+1+1 by omega,turn,turn (4*t+1+1),turn (4*t+1),
        turn (4*t),ih,show (4*t+1+1+1)%4 = 3 by omega,show (4*t+1+1)%4 = 2 by omega,
        show (4*t+1)%4 = 1 by omega,show (4*t)%4 = 0 by omega]
    simp
    constructor <;> ring

/-- The next argument needs only one position missing any given initial neighborhood. -/
theorem distant (N : ℕ) : ∃ n ≥ N, ∀ j < N, ¬ Adjacent (position j) (position n) := by
  let L := (range N).sup fun j => (position j).1.natAbs
  let t := L+N+1
  let n := 4*((4*t)^2)
  have coord : (position n).1 = -4*(t:ℤ) := by
    unfold position
    rw [show n/4 = (4*t)^2 by unfold n; omega,corner,
        show n%4 = 0 by unfold n; omega]
    rfl
  have big : N ≤ n := by
    have : N < t := by unfold t; omega
    unfold n
    nlinarith
  refine ⟨n,big,?_⟩
  intro j hj adj
  have near := adj.2.1
  rw [coord] at near
  have small : (position j).1.natAbs ≤ L :=
    le_sup (f:=fun u => (position u).1.natAbs) (mem_range.mpr hj)
  unfold t at near
  omega

variable {a : ℕ → ℕ} (g : ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))

include g in
theorem escape (m : ℕ) : ∃ N ≥ 4, ∀ n ≥ N, m < a n := by
  induction m with
  | zero =>
    exact ⟨4,le_rfl,fun n hn => lt_trans Nat.zero_lt_one (g n hn).1.1⟩
  | succ m ih =>
    obtain ⟨N,hN,h⟩ := ih
    by_cases hx : ∃ i, a i = m+1
    · obtain ⟨i,hi⟩ := hx
      refine ⟨max N (i+1),by omega,?_⟩
      intro n hn
      have e := (g n (by omega)).1.2.1 i (by omega)
      have := h n (by omega)
      omega
    · refine ⟨N,hN,?_⟩
      intro n hn
      have e : a n ≠ m+1 := fun w => hx ⟨n,w⟩
      have := h n hn
      omega

include g in
theorem blocks {m : ℕ} (hm : 1 < m) (miss : ¬ ∃ i, a i = m) :
    ∃ N ≥ 4, ∀ n ≥ N, ∃ i < n, Adjacent (position i) (position n) ∧
      ¬ m.Coprime (a i) := by
  obtain ⟨N,hN,h⟩ := escape g m
  refine ⟨N,hN,?_⟩
  intro n hn
  by_contra! neg
  exact (h n hn).not_ge ((g n (hN.trans hn)).2
    ⟨hm,fun i _ e => miss ⟨i,e⟩,fun i hi adj => neg i hi adj⟩)

include g in
theorem prime_power {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : ∃ n, a n = p^k := by
  by_contra miss
  obtain ⟨N,hN,h⟩ := blocks g (Nat.one_lt_pow hk hp.one_lt) miss
  have obstruction (n : ℕ) (hn : N ≤ n) :
      ∃ j < n, Adjacent (position j) (position n) ∧ p ∣ a j := by
    obtain ⟨j,hj,adj,bad⟩ := h n hn
    refine ⟨j,hj,adj,?_⟩
    by_contra no
    exact bad ((hp.coprime_iff_not_dvd.mpr no).pow_left k)
  obtain ⟨n,hn,far⟩ := distant N
  obtain ⟨j,_,adj,pj⟩ := obstruction n hn
  have hj : N ≤ j := le_of_not_gt fun e => far j e adj
  obtain ⟨i,hi,edge,pi⟩ := obstruction j hj
  exact hp.coprime_iff_not_dvd.mp
    (((g j (hN.trans hj)).1.2.2 i hi edge).of_dvd_left pj) pi

/-- Realizing the powers forces arbitrarily late multiples. -/
theorem frequent_of_powers {m : ℕ} (hm : 1 < m)
    (h : ∀ k : ℕ, k ≠ 0 → ∃ n, a n = m^k) (N : ℕ) : ∃ n ≥ N, m ∣ a n := by
  let k := (range N).sup a + 1
  have hk : k ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨n,e⟩ := h k hk
  refine ⟨n,?_,e.symm ▸ dvd_pow_self m hk⟩
  by_contra! hn
  have low : a n < k := Nat.lt_succ_of_le (le_sup (f:=a) (mem_range.mpr hn))
  have high : k < m^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hm k)
  omega

include g in
theorem powers_of_free {m : ℕ} (hm : 1 < m)
    (free : ∀ N : ℕ, ∃ n ≥ N, ∀ i < n, Adjacent (position i) (position n) →
      m.Coprime (a i)) (k : ℕ) (hk : k ≠ 0) : ∃ n, a n = m^k := by
  by_contra miss
  obtain ⟨N,_,h⟩ := blocks g (Nat.one_lt_pow hk hm) miss
  obtain ⟨n,hn,clean⟩ := free N
  obtain ⟨i,hi,adj,bad⟩ := h n hn
  exact bad ((clean i hi adj).pow_left k)

include g in
theorem extend {p d : ℕ} (hp : p.Prime) (hd : 1 < p*d)
    (h : ∀ N : ℕ, ∃ n ≥ N, d ∣ a n ∧
      ∀ j < n, Adjacent (position j) (position n) → ¬p ∣ a j) :
    ∀ N : ℕ, ∃ n ≥ N, p*d ∣ a n := by
  apply frequent_of_powers hd
  apply powers_of_free g hd
  intro N
  obtain ⟨n,hn,dn,clean⟩ := h (max N 4)
  refine ⟨n,by omega,?_⟩
  intro j hj adj
  exact (hp.coprime_iff_not_dvd.mpr (clean j hj adj)).mul_left
    (((g n (by omega)).1.2.2 j hj adj).of_dvd_left dn)

/-!
It remains to add a *new* smallest prime p to an existing squarefree product
d. To do so, we need some late d-multiples escaping the earlier p-neighbors.
There is no restriction on which multiple, or on the later neighbors.
We separate the first such extension (one prime to two) from extensions of
composite products. Both conditions are necessary, as witnessed by late
pd-multiples if the conjecture holds.
-/

/-- For two primes p < q, the q-multiples cannot eventually all be next
to earlier p-multiples. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 → a 2 = 5 → a 3 = 7 →
    (∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    ∀ N : ℕ, ∃ n ≥ N, q ∣ a n ∧
      ∀ j < n, Adjacent (position j) (position n) → ¬p ∣ a j

/-- The same escape for a squarefree composite d whose multiples occur
arbitrarily late, for a prime p strictly below its least factor. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 → a 2 = 5 → a 3 = 7 →
    (∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ p d : ℕ, p.Prime → 1 < d → Squarefree d → ¬d.Prime → p < d.minFac →
    (∀ N : ℕ, ∃ n ≥ N, d ∣ a n) →
    ∀ N : ℕ, ∃ n ≥ N, d ∣ a n ∧
      ∀ j < n, Adjacent (position j) (position n) → ¬p ∣ a j

include g in
theorem sufficient (u : H1) (v : H2)
    (s : a 0 = 2) (t : a 1 = 3) (w : a 2 = 5) (z : a 3 = 7) (m : ℕ) (hm : 1 < m) :
    ∀ N : ℕ, ∃ n ≥ N, m ∣ a n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases prime : m.Prime
    · exact frequent_of_powers hm (fun _ hk => prime_power g prime hk)
    by_cases sq : Squarefree m
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨d,e⟩ := Nat.minFac_dvd m
      change m = p*d at e
      have one := hp.one_lt
      have hd : 1 < d := by
        by_contra! small
        interval_cases d
        · simp at e
          omega
        · rw [e,mul_one] at prime
          contradiction
      have less : d < m := by rw [e]; nlinarith
      have dm : d ∣ m := e.symm ▸ dvd_mul_left d p
      have q := Nat.minFac_prime (n:=d) (by omega)
      have first : p < d.minFac := by
        have ep : p ≤ d.minFac :=
          Nat.minFac_le_of_dvd q.two_le (dvd_trans (Nat.minFac_dvd d) dm)
        refine lt_of_le_of_ne ep ?_
        intro he
        have pd : p ∣ d := he.symm ▸ Nat.minFac_dvd d
        exact Nat.squarefree_iff_prime_squarefree.mp sq p hp
          (by rw [e]; exact mul_dvd_mul (dvd_refl _) pd)
      have large : 1 < p*d := e ▸ hm
      rw [e]
      apply extend g hp large
      by_cases dp : d.Prime
      · exact u a s t w z g p d hp dp (first.trans_le (Nat.minFac_le (by omega)))
      · exact v a s t w z g p d hp hd (sq.squarefree_of_dvd dm) dp first (ih d less hd)
    · rw [Nat.squarefree_iff_prime_squarefree] at sq
      push Not at sq
      obtain ⟨p,hp,f,e⟩ := sq
      have hpp : p.Prime := hp
      rw [mul_assoc] at e
      let d := p*f
      change m = p*d at e
      have one := hpp.one_lt
      have pd : p ∣ d := dvd_mul_right _ _
      have pos : 0 < d := Nat.pos_of_ne_zero fun hh => by rw [hh,mul_zero] at e; omega
      have hd := lt_of_lt_of_le one (Nat.le_of_dvd pos pd)
      have less : d < m := by rw [e]; nlinarith
      have large : 1 < p*d := e ▸ hm
      rw [e]
      apply extend g hpp large
      intro N
      obtain ⟨n,hn,dn⟩ := ih d less hd (max N 4)
      refine ⟨n,by omega,dn,?_⟩
      intro j hj adj
      exact hpp.coprime_iff_not_dvd.mp
        (((g n (by omega)).1.2.2 j hj adj).of_dvd_left (dvd_trans pd dn))

theorem main : H1 → H2 → OMA.R_oeis_a257331_R1.H2 := by
  intro u v a s t w z g m hm
  by_contra miss
  obtain ⟨N,hN,h⟩ := blocks g hm miss
  obtain ⟨n,hn,dn⟩ := sufficient g u v s t w z m hm N
  obtain ⟨i,hi,adj,bad⟩ := h n hn
  exact bad (((g n (hN.trans hn)).1.2.2 i hi adj).of_dvd_left dn)

theorem necessary (surj : OMA.R_oeis_a257331_R1.H2) : H1 ∧ H2 := by
  have clean (a : ℕ → ℕ) (s : a 0 = 2) (t : a 1 = 3) (w : a 2 = 5) (z : a 3 = 7)
      (g : ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
      (p d : ℕ) (hp : p.Prime) (hd : 1 < d) (N : ℕ) :
      ∃ n ≥ N, d ∣ a n ∧ ∀ j < n, Adjacent (position j) (position n) → ¬p ∣ a j := by
    have hm : 1 < p*d := by nlinarith [hp.one_lt]
    obtain ⟨n,hn,h⟩ := frequent_of_powers hm
      (fun _ hk => surj a s t w z g _ (Nat.one_lt_pow hk hm)) (max N 4)
    refine ⟨n,by omega,dvd_trans (dvd_mul_left _ _) h,?_⟩
    intro j hj adj
    exact hp.coprime_iff_not_dvd.mp
      (((g n (by omega)).1.2.2 j hj adj).of_dvd_left (dvd_trans (dvd_mul_right _ _) h))
  exact ⟨fun a s t w z g p q hp hq _ => clean a s t w z g p q hp hq.one_lt,
    fun a s t w z g p d hp hd _ _ _ _ => clean a s t w z g p d hp hd⟩

end OMA.R_oeis_a257331_R1_H2_R1
