import OMAStatements.S_oeis_a155190

/-
# A155190: isolate exactly the 41 tabulated values

Credit: @retiredrats
Source: https://oeis.org/A155190
The first two hypotheses give an exact classification below 2^21.
H1 verifies the unique representations and the exceptional hole 216.
H2 is a double-coverage sieve, using only primes below 2^20.
H3 asks for a longer displacement from a first representation
when the next triangular number fails as well. It is conditional
on the existence of at least one prime representation.
-/
namespace OMA.R_oeis_a155190_R2
open OMA.S_oeis_a155190

def H1 : Prop :=
  (∀ n ∈ ([2, 4, 7, 9, 16, 25, 27, 42, 54, 61, 63, 70, 75, 87, 90, 121, 126, 129, 135, 186, 211, 246, 315, 333, 345, 396, 405, 540, 556, 690, 717, 801, 924, 960, 1080, 1863, 2376, 2826, 3900, 6210, 8316] : List ℕ), ¬IsTriangular n ∧
    ∃! t : ℕ, IsTriangular t ∧ t ≤ n ∧ (n-t).Prime) ∧
  (∀ t : ℕ, IsTriangular t → t ≤ 216 → ¬(216-t).Prime)

def H2 : Prop :=
  ∀ n : ℕ, n < 2097152 → n ∉ ([216, 2, 4, 7, 9, 16, 25, 27, 42, 54, 61, 63, 70, 75, 87, 90, 121, 126, 129, 135, 186, 211, 246, 315, 333, 345, 396, 405, 540, 556, 690, 717, 801, 924, 960, 1080, 1863, 2376, 2826, 3900, 6210, 8316] : List ℕ) →
    IsTriangular n ∨ ∃ a b : ℕ, a ≠ b ∧ IsTriangular a ∧ IsTriangular b ∧
      a ≤ n ∧ b ≤ n ∧ (n-a).Prime ∧ (n-b).Prime ∧ n-a < 1048576 ∧ n-b < 1048576

def H3 : Prop :=
  ∀ p k : ℕ, p.Prime → 2097152 ≤ p+k*(k+1)/2 → ¬IsTriangular (p+k*(k+1)/2) →
    (∀ i : ℕ, i < k → ¬(p+k*(k+1)/2-i*(i+1)/2).Prime) →
    ¬(p-(k+1)).Prime →
    ∃ d q : ℕ, 2 ≤ d ∧ q.Prime ∧ 2*p = 2*q+d*(2*k+d+1)

theorem twice (k : ℕ) : 2*(k*(k+1)/2) = k*(k+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with e|e
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp e) _
  · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp e.add_one) _

theorem below (one : H1) (two : H2) (n : ℕ) (h : n < 2097152) :
    (¬IsTriangular n ∧ ∃! t : ℕ, IsTriangular t ∧ t ≤ n ∧ (n-t).Prime) ↔
    n ∈ ([2, 4, 7, 9, 16, 25, 27, 42, 54, 61, 63, 70, 75, 87, 90, 121, 126, 129, 135, 186, 211, 246, 315, 333, 345, 396, 405, 540, 556, 690, 717, 801, 924, 960, 1080, 1863, 2376, 2826, 3900, 6210, 8316] : List ℕ) := by
  refine ⟨?_,one.1 n⟩
  rintro ⟨nt,t,⟨ht,le,pr⟩,uniq⟩
  by_contra away
  have ne : n ≠ 216 := by
    intro e
    subst n
    exact one.2 t ht le pr
  have outside : n ∉ ([216, 2, 4, 7, 9, 16, 25, 27, 42, 54, 61, 63, 70, 75, 87, 90, 121, 126, 129, 135, 186, 211, 246, 315, 333, 345, 396, 405, 540, 556, 690, 717, 801, 924, 960, 1080, 1863, 2376, 2826, 3900, 6210, 8316] : List ℕ) := by
    rw [List.mem_cons];exact fun x => x.elim ne away
  rcases two n h outside with tri|⟨a,b,d,ha,hb,la,lb,pa,pb,_⟩
  · exact nt tri
  · exact d ((uniq a ⟨ha,la,pa⟩).trans (uniq b ⟨hb,lb,pb⟩).symm)

theorem shift (k d : ℕ) :
    2*((k+d)*(k+d+1)/2) = 2*(k*(k+1)/2)+d*(2*k+d+1) := by
  rw [twice,twice]
  ring

theorem above (far : H3) (n : ℕ) (big : 2097152 ≤ n) (nt : ¬IsTriangular n)
    (unique : ∃! t : ℕ, IsTriangular t ∧ t ≤ n ∧ (n-t).Prime) : False := by
  obtain ⟨t,⟨⟨k,rfl⟩,lt,hp⟩,only⟩ := unique
  let p := n-k*(k+1)/2
  have eq : p+k*(k+1)/2 = n := Nat.sub_add_cancel lt
  have prior : ∀ i : ℕ, i < k → ¬(p+k*(k+1)/2-i*(i+1)/2).Prime := by
    intro i hi pr
    rw [eq] at pr
    have u : i*(i+1) < k*(k+1) := Nat.mul_lt_mul_of_lt_of_le hi (by omega) (by omega)
    have less : i*(i+1)/2 < k*(k+1)/2 := by
      rw [← twice i, ← twice k] at u
      omega
    have e := only _ ⟨⟨i,rfl⟩,less.le.trans lt,pr⟩
    omega
  have notnext : ¬(p-(k+1)).Prime := by
    intro pr
    have v := pr.two_le
    have s := shift k 1
    have e : (k+1)*(k+1+1)/2 = k*(k+1)/2+k+1 := by omega
    have bad := only ((k+1)*(k+1+1)/2) ⟨⟨k+1,rfl⟩,by omega,by
      rw [show n-(k+1)*(k+1+1)/2 = p-(k+1) by omega];exact pr⟩
    omega
  obtain ⟨d,q,dl,pq,rel⟩ := far p k hp (eq.symm ▸ big) (by rw [eq];exact nt) prior notnext
  have s := shift k d
  have ds : 0 < d*(2*k+d+1) := by positivity
  have t : (k+d)*(k+d+1)/2 + q = n := by omega
  have e := only ((k+d)*(k+d+1)/2) ⟨⟨k+d,rfl⟩,by omega,by
    rw [show n-(k+d)*(k+d+1)/2=q by omega];exact pq⟩
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a155190.main := by
  intro one two far
  apply (List.finite_toSet ([2, 4, 7, 9, 16, 25, 27, 42, 54, 61, 63, 70, 75, 87, 90, 121, 126, 129, 135, 186, 211, 246, 315, 333, 345, 396, 405, 540, 556, 690, 717, 801, 924, 960, 1080, 1863, 2376, 2826, 3900, 6210, 8316] : List ℕ)).subset
  rintro n ⟨nt,u⟩
  rcases lt_or_ge n 2097152 with h|h
  · exact (below one two n h).mp ⟨nt,u⟩
  · exact (above far n h nt u).elim

end OMA.R_oeis_a155190_R2
