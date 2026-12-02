import OMAReductions.R_mo_139058_R2

namespace PrimePairClusters
open Finset

/-- Admissible tuples of fifty distinct linear forms contain two primes at arbitrarily large arguments.
This is DHL*(50,2) in Kevin Ford, IMRN 2022, Appendix A. -/
def DHL50 : Prop :=
  ∀ (S : Finset ℕ) (u v : ℕ → ℕ), S.card=50 →
    (∀ i ∈ S, 0 < u i) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → u i*v j ≠ u j*v i) →
    (∀ l : ℕ, l.Prime → ∃ t : ℕ, ∀ i ∈ S, ¬ l ∣ u i*t+v i) →
    ∀ K : ℕ, ∃ t ≥ K, 1 < (S.filter fun i => (u i*t+v i).Prime).card

/-- Arbitrarily large finite sets in which every difference divides its two endpoints. -/
theorem choose_slopes (k : ℕ) : ∃ S : Finset ℕ, S.card=k ∧ (∀ i ∈ S, 0 < i) ∧
    ∀ a ∈ S, ∀ b ∈ S, a < b → b-a ∣ a := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,hk,hpos,diff⟩ := ih
    let M := (S.sup id).factorial
    have hM : 0 < M := Nat.factorial_pos _
    have bound (i : ℕ) (hi : i ∈ S) : i ≤ S.sup id := le_sup (f:=id) hi
    have absorbs (i : ℕ) (hi : i ∈ S) : i ∣ M := Nat.dvd_factorial (hpos i hi) (bound i hi)
    let T := S.image (fun i => M+i)
    have hnot : M ∉ T := by
      intro h
      obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have := hpos i hi; omega
    refine ⟨insert M T,?_,?_,?_⟩
    · rw [card_insert_of_notMem hnot,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),hk]
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact hM
      · obtain ⟨a,_,rfl⟩ := mem_image.mp h; omega
    · intro i hi j hj hij
      rcases mem_insert.mp hj with rfl|hj
      · rcases mem_insert.mp hi with rfl|hi
        · omega
        · obtain ⟨a,_,rfl⟩ := mem_image.mp hi; omega
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
      rcases mem_insert.mp hi with rfl|hi
      · simpa only [Nat.add_sub_cancel_left] using absorbs b hb
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
        have hab : a < b := by omega
        have hD : b-a ∣ M := Nat.dvd_factorial (by omega) ((Nat.sub_le _ _).trans (bound b hb))
        rw [show M+b-(M+a)=b-a by omega]
        exact dvd_add hD (diff a ha b hb hab)

theorem linear_root {l A B : ℕ} (h : l.Prime) (ha : ¬l ∣ A) : ∃ z : ℕ, l ∣ A*z+B := by
  let : Fact l.Prime := ⟨h⟩
  have hn : (A : ZMod l) ≠ 0 := fun eq => ha ((ZMod.natCast_eq_zero_iff A l).mp eq)
  let Z : ZMod l := -(B:ZMod l)/(A:ZMod l)
  refine ⟨Z.val,(ZMod.natCast_eq_zero_iff _ l).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [Z]
  field_simp
  ring

/-- Sieve the disallowed slopes with private prime divisors while preserving admissibility. -/
theorem progression (S T : Finset ℕ) (bad : ∀ c ∈ T, 0<c ∧ c ∉ S) :
    ∃ M r : ℕ, 0 < M ∧ (∀ a ∈ S, ∀ l : ℕ, l.Prime → l ∣ M → ¬l ∣ a*r+1) ∧
      ∀ c ∈ T, ∀ t : ℕ, ¬(c*(M*t+r)+1).Prime := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1,0,by decide,fun _ _ _ hl h => (hl.not_dvd_one h).elim,by simp⟩
  | @insert c T hct ih =>
    obtain ⟨M,r,hM,safe,prior⟩ := ih (fun i hi => bad i (mem_insert_of_mem hi))
    obtain ⟨hc,hcS⟩ := bad c (mem_insert_self _ _)
    obtain ⟨l,hbig,hl⟩ := Nat.exists_infinite_primes (M+c+S.sup id+1)
    have hlM : ¬l ∣ M := fun h => by have := Nat.le_of_dvd hM h; omega
    have hlc : ¬l ∣ c := fun h => by have := Nat.le_of_dvd hc h; omega
    have hlA : ¬ l ∣ c*M := fun h => (hl.dvd_mul.mp h).elim hlc hlM
    obtain ⟨z,hz⟩ := linear_root (B:=c*r+1) hl hlA
    let y := M*(z+l)+r
    have yl : l < c*y+1 := by
      have l1 : l ≤ M*l := Nat.le_mul_of_pos_left _ hM
      have l2 : M*l ≤ M*(z+l) := Nat.mul_le_mul_left _ (by omega)
      have l3 : y ≤ c*y := Nat.le_mul_of_pos_left _ hc
      dsimp [y] at *; omega
    have root : l ∣ c*y+1 := by
      rw [show c*y+1 = (c*M*z+(c*r+1)) + l*(c*M) by dsimp [y]; ring]
      exact dvd_add hz (dvd_mul_right _ _)
    refine ⟨M*l,y,Nat.mul_pos hM hl.pos,?_,?_⟩
    · intro a ha s hs hsm hsy
      rcases hs.dvd_mul.mp hsm with hOld|hNew
      · have d : s ∣ a*M*(z+l) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hOld _) _
        rw [show a*y+1 = a*M*(z+l) + (a*r+1) by dsimp [y]; ring] at hsy
        exact safe a ha s hs hOld ((Nat.dvd_add_right d).mp hsy)
      · have e : s=l := (Nat.prime_dvd_prime_iff_eq hs hl).mp hNew
        subst s
        let : Fact l.Prime := ⟨hl⟩
        have c0 := (ZMod.natCast_eq_zero_iff (c*y+1) l).mpr root
        have a0 := (ZMod.natCast_eq_zero_iff (a*y+1) l).mpr hsy
        push_cast at c0 a0
        have eq : (c:ZMod l) = (a:ZMod l) := by linear_combination (c:ZMod l)*a0-(a:ZMod l)*c0
        have ar : a ≤ S.sup id := le_sup (f:=id) ha
        have eq' := ((ZMod.natCast_eq_natCast_iff c a l).mp eq).eq_of_lt_of_lt (by omega) (by omega)
        exact hcS (eq' ▸ ha)
    · intro i hi t hprime
      rcases mem_insert.mp hi with hic|hi
      · subst i
        have big : l < c*(M*l*t+y)+1 := by
          exact yl.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _)
        have d : l ∣ c*(M*l*t+y)+1 := by
          rw [show c*(M*l*t+y)+1 = (c*y+1)+l*(c*M*t) by ring]
          exact dvd_add root (dvd_mul_right _ _)
        rcases hprime.eq_one_or_self_of_dvd l d with h|h
        · have := hl.two_le; omega
        · omega
      · apply prior i hi (l*t+(z+l))
        convert hprime using 1; dsimp [y]; ring

/-- The linear forms resulting from the finite sieve satisfy every local admissibility test. -/
theorem admissible {M r : ℕ} {S : Finset ℕ}
    (safe : ∀ a ∈ S, ∀ l : ℕ, l.Prime → l ∣ M → ¬l ∣ a*r+1)
    (l : ℕ) (hl : l.Prime) : ∃ t : ℕ, ∀ a ∈ S, ¬l ∣ a*(M*t+r)+1 := by
  by_cases hm : l ∣ M
  · exact ⟨0,fun a ha => by simpa using safe a ha l hl hm⟩
  obtain ⟨t,ct⟩ := linear_root (B:=r) hl hm
  refine ⟨t,fun a _ h => ?_⟩
  exact hl.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right ct a)).mp h)


open OMA.S_mo_139058

/-- If the earliest two prime slopes satisfy the divisibility rule, their prime values form a fixed point. -/
theorem firsts_fixed {a b n : ℕ} (hn : 0 < n) (hab : a < b) (hd : b-a ∣ a)
    (hp : (a*n+1).Prime) (hq : (b*n+1).Prime)
    (firsts : ∀ c : ℕ, 0 < c → c ≤ b → (c*n+1).Prime → c=a ∨ c=b) :
    f (a*n+1,b*n+1)=(a*n+1,b*n+1) := by
  let P := a*n+1
  let Q := b*n+1
  have hlt : P<Q := Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_right hab hn)
  have diff : Q-P=(b-a)*n := by dsimp [P,Q]; rw [Nat.sub_mul]; omega
  have hPN : P ≡ 1 [MOD Q-P] := by
    change a*n+1 ≡ 1 [MOD Q-P]
    rw [add_comm, Nat.add_modEq_left_iff, diff]
    exact Nat.mul_dvd_mul hd dvd_rfl
  have hQN : Q ≡ 1 [MOD Q-P] := (Nat.modEq_sub hlt.le).trans hPN
  have cls (s : ℕ) : (s:ℤ) ∈ A P Q ↔ s ≡ 1 [MOD Q-P] := by
    rw [OMA.R_mo_139058_R2.mem_progression hlt.le]
    have h : s*P ≡ s [MOD Q-P] := by simpa using hPN.mul_left s
    exact ⟨fun v => h.symm.trans v,fun v => h.trans v⟩
  have two {s : ℕ} (h : s.Prime) (hA : (s:ℤ) ∈ A P Q) (hQ : s ≤ Q) : s=P ∨ s=Q := by
    have nd : n ∣ Q-P := diff ▸ dvd_mul_left _ _
    have ns := ((cls s).mp hA).of_dvd nd
    obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' h.one_lt.le).mp ns.symm
    rw [Nat.mul_comm] at hc
    have eq : s=c*n+1 := by have := h.one_lt; omega
    have cp : 0<c := by
      by_contra! hc0
      exact h.ne_one (by simpa only [show c=0 by omega, zero_mul, zero_add] using eq)
    have cb : c ≤ b := by
      apply Nat.le_of_mul_le_mul_right _ hn
      change s ≤ b*n+1 at hQ
      omega
    have hp' : (c*n+1).Prime := eq ▸ h
    rcases firsts c cp cb hp' with h|h
    · exact Or.inl (by simpa only [P,h] using eq)
    · exact Or.inr (by simpa only [Q,h] using eq)
  have memP : P ∈ {s : ℕ | s.Prime ∧ (s:ℤ) ∈ A P Q} := ⟨hp,(cls _).mpr hPN⟩
  have feq : first P Q = P := by
    apply le_antisymm (Nat.sInf_le memP)
    apply le_csInf ⟨P,memP⟩
    intro s hs
    by_contra! h
    rcases two hs.1 hs.2 (h.le.trans hlt.le) with h|h <;> omega
  have memQ : Q ∈ {s : ℕ | s.Prime ∧ (s:ℤ) ∈ A P Q ∧ first P Q < s} :=
    ⟨hq,(cls _).mpr hQN,by rw [feq]; exact hlt⟩
  have seq : second P Q=Q := by
    apply le_antisymm (Nat.sInf_le memQ)
    apply le_csInf ⟨Q,memQ⟩
    intro s hs
    by_contra! h
    rcases two hs.1 hs.2.1 h.le with hh|hh
    · have hlt' := hs.2.2; rw [feq,hh] at hlt'; omega
    · omega
  exact Prod.ext feq seq

theorem unbounded_fixed (tuples : DHL50) (K : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ K ≤ q-p ∧ f (p,q)=(p,q) := by
  obtain ⟨S,hcard,hpos,difference⟩ := choose_slopes 50
  let T := (Icc 1 (S.sup id)).filter (· ∉ S)
  have Tinfo (c : ℕ) (hc : c ∈ T) : 0<c ∧ c ∉ S :=
    ⟨(mem_Icc.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩
  obtain ⟨M,r,hM,safe,sift⟩ := progression S T Tinfo
  let u : ℕ → ℕ := fun a => a*M
  let v : ℕ → ℕ := fun a => a*r+1
  have distinct (a : ℕ) (_ : a ∈ S) (b : ℕ) (_ : b ∈ S) (h : a ≠ b) : u a*v b ≠ u b*v a := by
    intro eq
    dsimp [u,v] at eq
    have : a*M = b*M := by nlinarith only [eq]
    exact h (Nat.eq_of_mul_eq_mul_right hM this)
  have adm (l : ℕ) (hl : l.Prime) : ∃ t : ℕ, ∀ a ∈ S, ¬ l ∣ u a*t+v a := by
    obtain ⟨t,ht⟩ := admissible safe l hl
    exact ⟨t,fun a ha => by simpa only [u,v,mul_add,mul_assoc,add_assoc] using ht a ha⟩
  obtain ⟨t,ht,plenty⟩ := tuples S u v hcard (fun a ha => Nat.mul_pos (hpos a ha) hM) distinct adm (K+1)
  let n := M*t+r
  have hKn : K < n := by have := Nat.le_mul_of_pos_left t hM; dsimp [n]; omega
  let R := S.filter fun a => (a*n+1).Prime
  have hR : 1 < R.card := by simpa only [R,n,u,v,mul_add,mul_assoc,add_assoc] using plenty
  let a := R.min' (card_pos.mp (by omega))
  have haR : a ∈ R := R.min'_mem _
  have hnE : (R.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem haR]; omega)
  let b := (R.erase a).min' hnE
  have hbE : b ∈ R.erase a := (R.erase a).min'_mem _
  have hbR := (mem_erase.mp hbE).2
  have hab : a < b := lt_of_le_of_ne (R.min'_le b hbR) (Ne.symm (mem_erase.mp hbE).1)
  have haS := (mem_filter.mp haR).1
  have hbS := (mem_filter.mp hbR).1
  have hp := (mem_filter.mp haR).2
  have hq := (mem_filter.mp hbR).2
  have firsts (c : ℕ) (hc : 0<c) (hcb : c ≤ b) (hcprime : (c*n+1).Prime) : c=a ∨ c=b := by
    have cS : c ∈ S := by
      by_contra H
      have hb : b ≤ S.sup id := le_sup (f:=id) hbS
      have cT : c ∈ T := mem_filter.mpr ⟨mem_Icc.mpr ⟨hc,hcb.trans hb⟩,H⟩
      exact sift c cT t hcprime
    by_cases h : c=a
    · exact Or.inl h
    · exact Or.inr (le_antisymm hcb ((R.erase a).min'_le _ (mem_erase.mpr ⟨h,mem_filter.mpr ⟨cS,hcprime⟩⟩)))
  have diff : b*n+1-(a*n+1)=(b-a)*n := by rw [Nat.sub_mul]; omega
  have hn : 0<n := by omega
  exact ⟨a*n+1,b*n+1,hp,hq,Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_right hab hn),
    by rw [diff]; exact hKn.le.trans (Nat.le_mul_of_pos_left n (by omega)),
    firsts_fixed hn hab (difference a haS b hbS hab) hp hq firsts⟩

#print axioms unbounded_fixed

end PrimePairClusters
