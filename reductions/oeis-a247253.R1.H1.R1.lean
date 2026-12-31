import OMAReductions.R_oeis_a247253_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A247253, conjecture 1
-- The existence argument follows Applegate, Havermann, Selcoe, Shevelev,
-- Sloane and Zumkeller, Theorem 1, https://arxiv.org/abs/1501.01669 .
-- The order of first multiples is also stated in A098550, comment 3a.

namespace OMA.R_oeis_a247253_R1_H1_R1
open OMA.S_oeis_a247253 (terms yellowstone idx)
open Finset

theorem len (k : ℕ) : (terms k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms,List.length_cons,ih]

theorem stable (m k i : ℕ) (hi : i < k+3) :
    (terms (k+m)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ,terms,List.reverse_cons,List.getD_append _ _ _ _
      (by rw [List.length_reverse,len];omega)]
    exact ih

theorem value {k i : ℕ} (hi : i < k+3) :
    (terms k).reverse.getD i 0 = yellowstone (i+1) := by
  unfold yellowstone
  rw [Nat.add_sub_cancel]
  have one := stable (i+1) k i hi
  have two := stable k (i+1) i (by omega)
  rw [Nat.add_comm k (i+1)] at one
  exact one.symm.trans two

theorem member {k v : ℕ} : v ∈ terms k ↔
    ∃ i, 1 ≤ i ∧ i < k+4 ∧ yellowstone i = v := by
  rw [← List.mem_reverse,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,e⟩
    have b := hi
    rw [List.length_reverse,len] at b
    exact ⟨i+1,by omega,by omega,by rw [← value b,List.getD_eq_getElem _ 0 hi,e]⟩
  · rintro ⟨i,hi,b,e⟩
    obtain _|i := i
    · omega
    have lt : i < (terms k).reverse.length := by rw [List.length_reverse,len];omega
    exact ⟨i,lt,by rw [← List.getD_eq_getElem _ 0 lt,value (by omega),e]⟩

theorem head0 (k : ℕ) : (terms k).getD 0 0 = yellowstone (k+3) := by
  have h := value (k:=k) (i:=k+2) (by omega)
  rw [List.getD_reverse _ (by rw [len];omega),len,show k+3-1-(k+2)=0 by omega] at h
  exact h

theorem head1 (k : ℕ) : (terms k).getD 1 0 = yellowstone (k+2) := by
  have h := value (k:=k) (i:=k+1) (by omega)
  rw [List.getD_reverse _ (by rw [len];omega),len,show k+3-1-(k+1)=1 by omega] at h
  exact h

theorem seed1 : yellowstone 1 = 1 := by rw [← value (k:=0) (i:=0) (by decide)];rfl
theorem seed2 : yellowstone 2 = 2 := by rw [← head1 0];rfl
theorem seed3 : yellowstone 3 = 3 := by rw [← head0 0];rfl

theorem step_formula (k : ℕ) : yellowstone (k+4) =
    sInf {v : ℕ | 0 < v ∧ (∀ i : ℕ, 1 ≤ i → i < k+4 → yellowstone i ≠ v) ∧
      v.Coprime (yellowstone (k+3)) ∧ 1 < v.gcd (yellowstone (k+2))} := by
  rw [show k+4=k+1+3 by omega,← head0,terms]
  change OMA.S_oeis_a247253.next (terms k) = _
  unfold OMA.S_oeis_a247253.next
  rw [head0,head1]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq,member,not_exists,not_and,Nat.coprime_iff_gcd_eq_one]

theorem share {u v r : ℕ} (hr : 1 < r) (hu : 0 < u) (a : r ∣ u) (b : r ∣ v) :
    1 < u.gcd v :=
  hr.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hu) (Nat.dvd_gcd a b))

theorem least {s : Set ℕ} (h : s.Nonempty) : IsLeast s (sInf s) :=
  ⟨Nat.sInf_mem h,fun _ x => Nat.sInf_le x⟩

theorem step (k : ℕ) :
    IsLeast {v : ℕ | 0 < v ∧ (∀ i : ℕ, 1 ≤ i → i < k+4 → yellowstone i ≠ v) ∧
      v.Coprime (yellowstone (k+3)) ∧ 1 < v.gcd (yellowstone (k+2))}
      (yellowstone (k+4)) := by
  induction k using Nat.strong_induction_on with
  | h k prev =>
   match k with
   | 0 =>
    rw [step_formula]
    apply least
    refine ⟨4,by decide,?_,by rw [seed3];decide,by rw [seed2];decide⟩
    intro i hi b
    interval_cases i <;> simp [seed1,seed2,seed3]
   | k+1 =>
    have ih := prev k (by omega)
    have hy : 1 < yellowstone (k+3) := by
      cases k with
      | zero => rw [seed3];decide
      | succ j =>
        have st := prev j (by omega)
        have sub := st.1.2.1 1 (by decide) (by omega)
        rw [seed1] at sub
        have pos := st.1.1
        change 1 < yellowstone (j+4)
        omega
    let b := (range (k+5)).sup yellowstone
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (b+1)
    have bound (i : ℕ) (hi : i < k+5) : yellowstone i < p :=
      lt_of_le_of_lt (le_sup (f:=yellowstone) (mem_range.mpr hi) : yellowstone i ≤ b) hp
    have cop : p.Coprime (yellowstone (k+4)) := pr.coprime_iff_not_dvd.mpr
      (fun h => (bound _ (by omega)).not_ge (Nat.le_of_dvd ih.1.1 h))
    have wide : p ≤ p*yellowstone (k+3) := by nlinarith
    rw [step_formula (k+1)]
    apply least
    refine ⟨p*yellowstone (k+3),by have := pr.pos;omega,?_,
      cop.mul_left ih.1.2.2.1.symm,
      share hy (by have := pr.pos;omega) (dvd_mul_left _ _) (dvd_refl _)⟩
    intro i _ hi
    exact ne_of_lt ((bound i (by omega)).trans_le wide)

theorem rule {n : ℕ} (hn : 4 ≤ n) :
    IsLeast {v : ℕ | 0 < v ∧ (∀ i : ℕ, 1 ≤ i → i < n → yellowstone i ≠ v) ∧
      v.Coprime (yellowstone (n-1)) ∧ 1 < v.gcd (yellowstone (n-2))}
      (yellowstone n) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [show n=k+4 by omega]
  exact step k

theorem pos {i : ℕ} (hi : 1 ≤ i) : 0 < yellowstone i := by
  by_cases h : 4 ≤ i
  · exact (rule h).1.1
  interval_cases i <;> simp [seed1,seed2,seed3]

theorem different {i j : ℕ} (hi : 1 ≤ i) (lt : i < j) : yellowstone i ≠ yellowstone j := by
  by_cases h : 4 ≤ j
  · exact (rule h).1.2.1 i hi lt
  have low : 2 ≤ j := by omega
  interval_cases j <;> interval_cases i <;> simp [seed1,seed2,seed3]

theorem escape (m : ℕ) : ∃ N ≥ 4, ∀ i ≥ N, m < yellowstone i := by
  induction m with
  | zero => exact ⟨4,le_rfl,fun _ h => pos (by omega)⟩
  | succ m ih =>
    obtain ⟨N,hN,h⟩ := ih
    by_cases hit : ∃ j, 1 ≤ j ∧ yellowstone j = m+1
    · obtain ⟨j,hj,e⟩ := hit
      refine ⟨max N (j+1),by omega,?_⟩
      intro i hi
      have ne := different hj (show j < i by omega)
      have := h i (by omega)
      omega
    · refine ⟨N,hN,?_⟩
      intro i hi
      have ne : yellowstone i ≠ m+1 := fun e => hit ⟨i,by omega,e⟩
      have := h i hi
      omega

theorem anchor {n : ℕ} (hn : 4 ≤ n) :
    ∃ r : ℕ, r.Prime ∧ r ∣ yellowstone (n-2) ∧ r ∣ yellowstone n ∧
      r.Coprime (yellowstone (n-1)) := by
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd (rule hn).1.2.2.2.ne'
  have a := d.trans (Nat.gcd_dvd_left _ _)
  exact ⟨r,hr,d.trans (Nat.gcd_dvd_right _ _),a,((rule hn).1.2.2.1).of_dvd_left a⟩

theorem passed {n v : ℕ} (hn : 4 ≤ n) (hv : 0 < v) (lt : v < yellowstone n)
    (cop : v.Coprime (yellowstone (n-1))) (g : 1 < v.gcd (yellowstone (n-2))) :
    ∃ i, 1 ≤ i ∧ i < n ∧ yellowstone i = v := by
  by_contra! h
  exact lt.not_ge ((rule hn).2 ⟨hv,h,cop,g⟩)

/-- At a new prime's first multiple, the other factor is a prime
already dividing the term two places back. -/
theorem first_shape {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (d : p ∣ yellowstone n)
    (fresh : ∀ i, 1 ≤ i → i < n → ¬p ∣ yellowstone i) :
    ∃ r : ℕ, r.Prime ∧ r ∣ yellowstone (n-2) ∧ yellowstone n = p*r := by
  obtain ⟨r,hr,old,dr,cop⟩ := anchor hn
  have no : ¬ p ∣ r := fun h => fresh (n-2) (by omega) (by omega) (h.trans old)
  have lo := Nat.le_of_dvd (pos (i:=n) (by omega))
    ((hp.coprime_iff_not_dvd.mpr no).mul_dvd_of_dvd_of_dvd d dr)
  refine ⟨r,hr,old,le_antisymm ?_ lo⟩
  have h := hp.coprime_iff_not_dvd.mpr (fresh (n-1) (by omega) (by omega))
  have good := Nat.mul_pos hp.pos hr.pos
  refine (rule hn).2 ⟨good,?_,h.mul_left cop,share hr.one_lt good (dvd_mul_left r p) old⟩
  intro i hi lt e
  exact fresh i hi lt (e.symm ▸ dvd_mul_right p r)

/-- There are new prime divisors of arbitrarily large size. -/
theorem unbounded (N : ℕ) : ∃ q : ℕ, q.Prime ∧ N < q ∧ ∃ i, 1 ≤ i ∧ q ∣ yellowstone i := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N+1)
  by_contra! h
  obtain ⟨n,hn,large⟩ := escape (p*p)
  obtain ⟨r,hr,old,_,cop⟩ := anchor hn
  have rp : r ≤ N := le_of_not_gt fun lt => h r hr lt (n-2) (by omega) old
  have pc := pr.coprime_iff_not_dvd.mpr (h p pr hp (n-1) (by omega))
  have good := Nat.mul_pos pr.pos hr.pos
  obtain ⟨i,hi,_,e⟩ := passed hn good
    ((Nat.mul_le_mul_left p (le_trans rp (by omega))).trans_lt (large n le_rfl))
    (pc.mul_left cop) (share hr.one_lt good (dvd_mul_left r p) old)
  exact h p pr hp i hi (e.symm ▸ dvd_mul_right p r)

theorem late_multiple {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ i ≥ N, 1 ≤ i ∧ p ∣ yellowstone i := by
  let b := (range (N+4)).sup yellowstone
  let t := p^(b+1)
  have large : b < t := Nat.lt_succ_self b |>.trans
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _))
  obtain ⟨q,hq,qt,hit⟩ := unbounded t
  let n := sInf {i | 1 ≤ i ∧ q ∣ yellowstone i}
  have ent : 1 ≤ n ∧ q ∣ yellowstone n := Nat.sInf_mem
    (show {i | 1 ≤ i ∧ q ∣ yellowstone i}.Nonempty from hit)
  have fresh (i : ℕ) (hi : 1 ≤ i) (lt : i < n) : ¬q ∣ yellowstone i :=
    fun d => lt.not_ge (Nat.sInf_le (show i ∈ {u | 1 ≤ u ∧ q ∣ yellowstone u} from ⟨hi,d⟩))
  have bound (i : ℕ) (hi : i < N+4) : yellowstone i ≤ b :=
    le_sup (f:=yellowstone) (mem_range.mpr hi)
  have big : N+4 ≤ n := by
    by_contra! small
    exact (large.trans qt).not_ge ((Nat.le_of_dvd (pos ent.1) ent.2).trans (bound n small))
  have hn : 4 ≤ n := by omega
  obtain ⟨r,hr,old,e⟩ := first_shape hn hq ent.2 fresh
  by_cases pre : p ∣ yellowstone (n-1)
  · exact ⟨n-1,by omega,by omega,pre⟩
  have rc := ((rule hn).1.2.2.1).of_dvd_left
    (show r ∣ yellowstone n by rw [e];exact dvd_mul_left _ _)
  have tc : t.Coprime (yellowstone (n-1)) :=
    (hp.coprime_iff_not_dvd.mpr pre).pow_left _
  have good := Nat.mul_pos (show 0 < t by omega) hr.pos
  have lt : t*r < yellowstone n := by rw [e];exact Nat.mul_lt_mul_of_pos_right qt hr.pos
  obtain ⟨i,hi,_,ei⟩ := passed hn good lt (tc.mul_left rc)
    (share hr.one_lt good (dvd_mul_left r t) old)
  refine ⟨i,?_,hi,?_⟩
  · by_contra! small
    have u := bound i (by omega)
    rw [ei] at u
    nlinarith [hr.one_lt]
  · rw [ei]
    exact dvd_trans (dvd_pow_self p (Nat.succ_ne_zero b)) (dvd_mul_right t r)

/-- Two positions after any multiple the prime itself is eligible
if still unused. -/
theorem follow {p i : ℕ} (hp : p.Prime) (hi : 4 ≤ i) (d : p ∣ yellowstone i)
    (miss : ∀ u, 1 ≤ u → u < i+2 → yellowstone u ≠ p) :
    yellowstone (i+2) ≤ p := by
  have co := (rule (show 4 ≤ i+1 by omega)).1.2.2.1
  rw [Nat.add_sub_cancel] at co
  exact (rule (show 4 ≤ i+2 by omega)).2
    ⟨hp.pos,miss,co.symm.of_dvd_left d,share hp.one_lt hp.pos (dvd_refl _) d⟩

theorem appears {p : ℕ} (hp : p.Prime) : 1 ≤ idx p ∧ yellowstone (idx p) = p := by
  apply Nat.sInf_mem (s:={i | 1 ≤ i ∧ yellowstone i = p})
  by_contra miss
  obtain ⟨N,hN,big⟩ := escape p
  obtain ⟨i,hi,_,d⟩ := late_multiple hp N
  have small := follow hp (hN.trans hi) d (fun u hu _ e => miss ⟨u,hu,e⟩)
  exact (big (i+2) (by omega)).not_ge small

theorem at_index {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (e : yellowstone i = p) :
    idx p = i := by
  obtain ⟨j,h⟩ := appears hp
  rcases lt_trichotomy (idx p) i with a|a|a
  · exact (different j a (h.trans e.symm)).elim
  · exact a
  · exact (different hi a (e.trans h.symm)).elim

theorem early {i p : ℕ} (hi : 1 ≤ i) (d : p ∣ yellowstone i) (hp : 3 < p) : 4 ≤ i := by
  have h := Nat.le_of_dvd (pos hi) d
  by_contra! low
  interval_cases i <;> simp only [seed1,seed2,seed3] at h <;> omega

theorem prior_multiple {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (large : 3 < q) (lt : p < q) (hn : 1 ≤ n) (d : q ∣ yellowstone n) :
    ∃ i, 1 ≤ i ∧ i < n ∧ p ∣ yellowstone i := by
  suffices aux : ∀ m : ℕ, 1 ≤ m → q ∣ yellowstone m →
      (∀ j, 1 ≤ j → j < m → ¬q ∣ yellowstone j) →
      ∃ i, 1 ≤ i ∧ i < m ∧ p ∣ yellowstone i by
    let m := sInf {i | 1 ≤ i ∧ q ∣ yellowstone i}
    have e : 1 ≤ m ∧ q ∣ yellowstone m := Nat.sInf_mem
      (show {i | 1 ≤ i ∧ q ∣ yellowstone i}.Nonempty from ⟨n,hn,d⟩)
    have mn : m ≤ n := Nat.sInf_le (show n ∈ {i | 1 ≤ i ∧ q ∣ yellowstone i} from ⟨hn,d⟩)
    obtain ⟨i,a,b,c⟩ := aux m e.1 e.2 (fun j hj h d =>
      h.not_ge (Nat.sInf_le (show j ∈ {i | 1 ≤ i ∧ q ∣ yellowstone i} from ⟨hj,d⟩)))
    exact ⟨i,a,b.trans_le mn,c⟩
  clear d hn n
  intro n hn d old
  have hi := early hn d large
  obtain ⟨r,hr,dr,e⟩ := first_shape hi hq d old
  by_cases pre : p ∣ yellowstone (n-1)
  · exact ⟨n-1,by omega,by omega,pre⟩
  have rc := ((rule hi).1.2.2.1).of_dvd_left
    (show r ∣ yellowstone n by rw [e];exact dvd_mul_left _ _)
  have good := Nat.mul_pos hp.pos hr.pos
  obtain ⟨i,a,b,c⟩ := passed hi good
    (by rw [e];exact Nat.mul_lt_mul_of_pos_right lt hr.pos)
    ((hp.coprime_iff_not_dvd.mpr pre).mul_left rc)
    (share hr.one_lt good (dvd_mul_left _ _) dr)
  exact ⟨i,a,b,by rw [c];exact dvd_mul_right _ _⟩

/-- For a prime q occurring at n+2, q already divides the term at n. -/
theorem two_back {q b : ℕ} (hq : q.Prime) (big : 3 < q)
    (hb : 1 ≤ b) (eq : yellowstone b = q) : 4 ≤ b-2 ∧ q ∣ yellowstone (b-2) := by
  have b4 := early hb (show q ∣ yellowstone b by rw [eq]) big
  obtain ⟨r,hr,dr,d,_⟩ := anchor b4
  rw [eq] at d
  have ri := (Nat.prime_dvd_prime_iff_eq hr hq).mp d
  subst r
  exact ⟨early (by omega) dr big,dr⟩

/-- A delay forces two different prime divisors of the preceding term
with separate roles in the next two choices. -/
theorem delayed {p r i : ℕ} (hp : p.Prime) (hr : r.Prime) (hi : 4 ≤ i)
    (e : yellowstone i = p*r) (old : r ∣ yellowstone (i-2))
    (miss : ∀ j, 1 ≤ j → j ≤ i+2 → yellowstone j ≠ p) :
    yellowstone (i+2) < p ∧ r ∣ yellowstone (i+2) ∧
    ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s ≠ r ∧
      s*t ∣ yellowstone (i-1) ∧ t ∣ yellowstone (i+1) ∧ r*s ∣ yellowstone (i+2) := by
  have d : p ∣ yellowstone i := by rw [e];exact dvd_mul_right _ _
  have lt := lt_of_le_of_ne (follow hp hi d (fun j hj h => miss j hj h.le))
    (miss (i+2) (by omega) le_rfl)
  obtain ⟨u,hu,du,uy,co⟩ := anchor (show 4 ≤ i+2 by omega)
  rw [Nat.add_sub_cancel,e] at du
  have ur : u = r := by
    rcases hu.dvd_mul.mp du with up|ur
    · have up' := (Nat.prime_dvd_prime_iff_eq hu hp).mp up
      exact (lt.not_ge (up' ▸ Nat.le_of_dvd (pos (by omega)) uy)).elim
    · exact (Nat.prime_dvd_prime_iff_eq hu hr).mp ur
  subst u
  have blocked : ¬(yellowstone (i+2)).Coprime (yellowstone (i-1)) := by
    intro good
    have py := pos (i:=i+2) (by omega)
    obtain ⟨j,hj,ji,v⟩ := passed hi py
      (by rw [e]; nlinarith [hr.one_lt,hp.pos]) good (share hr.one_lt py uy old)
    exact different hj (show j < i+2 by omega) v
  obtain ⟨s,hs,ds⟩ := Nat.exists_prime_and_dvd
    (show (yellowstone (i+2)).gcd (yellowstone (i-1)) ≠ 1 from blocked)
  have sy := ds.trans (Nat.gcd_dvd_left _ _)
  have sb := ds.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨t,ht,tb,ta,_⟩ := anchor (show 4 ≤ i+1 by omega)
  rw [show i+1-2=i-1 by omega] at tb
  have st : ¬s ∣ t := by
    have h := (rule (show 4 ≤ i+2 by omega)).1.2.2.1.of_dvd_left sy
    exact fun v => hs.coprime_iff_not_dvd.mp h (v.trans ta)
  have rs : ¬r ∣ s := by
    have ri : r ∣ yellowstone i := by rw [e];exact dvd_mul_left _ _
    have h := (rule hi).1.2.2.1.of_dvd_left ri
    exact fun v => hr.coprime_iff_not_dvd.mp h (v.trans sb)
  exact ⟨lt,uy,s,t,hs,ht,fun h => st (h ▸ dvd_refl _),fun h => rs (h ▸ dvd_refl _),
    (hs.coprime_iff_not_dvd.mpr st).mul_dvd_of_dvd_of_dvd sb tb,ta,
    (hr.coprime_iff_not_dvd.mpr rs).mul_dvd_of_dvd_of_dvd uy sy⟩

theorem entry {p : ℕ} (hp : p.Prime) (large : 3 < p) :
    ∃ i r : ℕ, 4 ≤ i ∧ r.Prime ∧ r ∣ yellowstone (i-2) ∧ yellowstone i = p*r ∧
      ∀ u, 1 ≤ u → u < i → ¬p ∣ yellowstone u := by
  let i := sInf {u | 1 ≤ u ∧ p ∣ yellowstone u}
  have e : 1 ≤ i ∧ p ∣ yellowstone i := by
    obtain ⟨j,_,hj,d⟩ := late_multiple hp 1
    exact Nat.sInf_mem (show {u | 1 ≤ u ∧ p ∣ yellowstone u}.Nonempty from ⟨j,hj,d⟩)
  have hi := early e.1 e.2 large
  have f (u : ℕ) (hu : 1 ≤ u) (lt : u < i) : ¬p ∣ yellowstone u :=
    fun d => lt.not_ge (Nat.sInf_le (show u ∈ {v | 1 ≤ v ∧ p ∣ yellowstone v} from ⟨hu,d⟩))
  obtain ⟨r,hr,old,y⟩ := first_shape hi hp e.2 f
  exact ⟨i,r,hi,hr,old,y,f⟩

/-- At the first entry of q, every smaller prime either divides the
preceding term or has already been paired with the same prime v. -/
theorem paired {p q v k : ℕ} (hp : p.Prime) (lt : p < q) (hv : v.Prime)
    (hk : 4 ≤ k) (e : yellowstone k = q*v) (old : v ∣ yellowstone (k-2)) :
    p ∣ yellowstone (k-1) ∨ ∃ u, 1 ≤ u ∧ u < k ∧ yellowstone u = p*v := by
  by_cases pre : p ∣ yellowstone (k-1)
  · exact Or.inl pre
  have vc := ((rule hk).1.2.2.1).of_dvd_left
    (show v ∣ yellowstone k by rw [e];exact dvd_mul_left _ _)
  have good := Nat.mul_pos hp.pos hv.pos
  exact Or.inr (passed hk good
    (by rw [e];exact Nat.mul_lt_mul_of_pos_right lt hv.pos)
    ((hp.coprime_iff_not_dvd.mpr pre).mul_left vc)
    (share hv.one_lt good (dvd_mul_left _ _) old))

/-!
Only delayed entries need to be considered. A delay has a five-term
witness. At i-2, i and i+2 there is a common prime r. The term at
i-1 has two distinct prime factors s and t, one shared with i+2 and
the other with i+1. In particular r*s < p, where p enters at i.
The next prime q cannot enter at i+2. If it uses the same r, it cannot
enter at i+1 either. For a different partner v, the earlier pairing
with p can be skipped only when the preceding term is divisible by p.

The two tests below involve only finite prefixes of the permutation.
They make no assumption that every prime arrives precisely two steps
after its first multiple, which already fails for 7.
-/

/-- Shared partner at the two first multiples. -/
def H1 : Prop := ∀ n : ℕ, n%2 = 0 → 1 ≤ n →
  let p := Nat.nth Nat.Prime (n-1)
  let q := Nat.nth Nat.Prime n
  ∀ i k b r s t : ℕ, 4 ≤ i → i+3 ≤ k → k ≤ b →
    r.Prime → s.Prime → t.Prime → s ≠ t → s ≠ r →
    r ∣ yellowstone (i-2) → s*t ∣ yellowstone (i-1) →
    yellowstone i = p*r → t ∣ yellowstone (i+1) →
    r*s ∣ yellowstone (i+2) → yellowstone (i+2) < p →
    (∀ u, 1 ≤ u → u < i → ¬p ∣ yellowstone u) →
    (∀ u, 1 ≤ u → u < k → ¬q ∣ yellowstone u) →
    yellowstone k = q*r → q ∣ yellowstone b → yellowstone (b+2) = q →
    ∃ u, 1 ≤ u ∧ u ≤ b+1 ∧ yellowstone u = p

/-- Different partners. At the second entry we also know why the
smaller candidate p*v was unavailable. -/
def H2 : Prop := ∀ n : ℕ, n%2 = 0 → 1 ≤ n →
  let p := Nat.nth Nat.Prime (n-1)
  let q := Nat.nth Nat.Prime n
  ∀ i k b r s t v : ℕ, 4 ≤ i → i < k → k ≠ i+2 → k ≤ b →
    r.Prime → s.Prime → t.Prime → s ≠ t → s ≠ r →
    r ∣ yellowstone (i-2) → s*t ∣ yellowstone (i-1) →
    yellowstone i = p*r → t ∣ yellowstone (i+1) →
    r*s ∣ yellowstone (i+2) → yellowstone (i+2) < p →
    (∀ u, 1 ≤ u → u < i → ¬p ∣ yellowstone u) →
    (∀ u, 1 ≤ u → u < k → ¬q ∣ yellowstone u) →
    v.Prime → v ≠ r → v ∣ yellowstone (k-2) → yellowstone k = q*v →
    (p ∣ yellowstone (k-1) ∨ ∃ u, 1 ≤ u ∧ u < k ∧ yellowstone u = p*v) →
    q ∣ yellowstone b → yellowstone (b+2) = q →
    ∃ u, 1 ≤ u ∧ u ≤ b+1 ∧ yellowstone u = p

theorem main : H1 → H2 → OMA.R_oeis_a247253_R1.H1 := by
  intro same diff n even posn
  let p := Nat.nth Nat.Prime (n-1)
  let q := Nat.nth Nat.Prime n
  have hp : p.Prime := Nat.prime_nth_prime _
  have hq : q.Prime := Nat.prime_nth_prime _
  have lt : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show n-1 < n by omega)
  change idx p < idx q
  obtain ⟨hindex,eq⟩ := appears hq
  have gp := hp.two_le
  have gq : 3 < q := by
    have pp : 2 < p := by
      have first := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n-1 by omega)
      rw [Nat.nth_prime_zero_eq_two] at first
      exact first
    omega
  let b := idx q-2
  obtain ⟨b4,db⟩ := two_back hq gq hindex eq
  have endq : b+2 = idx q := by unfold b;omega
  have byq : yellowstone (b+2) = q := endq.symm ▸ eq
  by_cases lp : 3 < p
  swap
  · have ep : p = 2 ∨ p = 3 := by omega
    rcases ep with a|a
    · rw [a,at_index Nat.prime_two (by decide) seed2];omega
    · rw [a,at_index Nat.prime_three (by decide) seed3];omega
  obtain ⟨i,r,hi,hr,old,ei,fi⟩ := entry hp lp
  obtain ⟨k,v,hk,hv,oldv,ek,fk⟩ := entry hq gq
  have kb : k ≤ b := by
    by_contra! low
    exact fk b (by omega) low db
  have ik : i < k := by
    obtain ⟨j,hj,jk,d⟩ := prior_multiple hp hq gq lt (show 1 ≤ k by omega)
      (by rw [ek];exact dvd_mul_right _ _)
    have ij : i ≤ j := le_of_not_gt (fun ji => fi j hj ji d)
    omega
  by_contra! fail
  have miss (u : ℕ) (hu : 1 ≤ u) (low : u ≤ b+1) : yellowstone u ≠ p := by
    intro eup
    have := at_index hp hu eup
    omega
  obtain ⟨small,_,s,t,hs,ht,st,sr,ds,dt,dy⟩ :=
    delayed hp hr hi ei old (fun j hj lo => miss j hj (by omega))
  have jump : k ≠ i+2 := by
    intro j
    rw [← j,ek] at small
    nlinarith [hv.one_lt]
  have witness : ∃ u, 1 ≤ u ∧ u ≤ b+1 ∧ yellowstone u = p := by
    by_cases vr : v = r
    · subst v
      have gap : i+3 ≤ k := by
        have no : k ≠ i+1 := by
          intro a
          have ri : r ∣ yellowstone (k-1) := by rw [a,Nat.add_sub_cancel,ei];exact dvd_mul_left _ _
          have rk : r ∣ yellowstone k := by rw [ek];exact dvd_mul_left _ _
          exact hr.coprime_iff_not_dvd.mp ((rule hk).1.2.2.1.of_dvd_left rk) ri
        omega
      exact same n even posn i k b r s t hi gap kb hr hs ht st sr old ds ei dt dy small
        fi fk ek db byq
    · exact diff n even posn i k b r s t v hi ik jump kb hr hs ht st sr old ds ei dt dy small
        fi fk hv vr oldv ek (paired hp lt hv hk ek oldv) db byq
  obtain ⟨u,hu,lo,eu⟩ := witness
  exact miss u hu lo eu

theorem necessary (order : OMA.R_oeis_a247253_R1.H1) : H1 ∧ H2 := by
  have win (n b : ℕ) (ev : n%2 = 0) (hn : 1 ≤ n)
      (e : yellowstone (b+2) = Nat.nth Nat.Prime n) :
      ∃ j, 1 ≤ j ∧ j ≤ b+1 ∧ yellowstone j = Nat.nth Nat.Prime (n-1) := by
    obtain ⟨a,c⟩ := appears (Nat.prime_nth_prime (n-1))
    have z := order n ev hn
    rw [at_index (Nat.prime_nth_prime n) (by omega) e] at z
    exact ⟨_,a,by omega,c⟩
  constructor
  · intro n ev hn p q i k b
    intros
    exact win n b ev hn (by assumption)
  · intro n ev hn p q i k b
    intros
    exact win n b ev hn (by assumption)

end OMA.R_oeis_a247253_R1_H1_R1
