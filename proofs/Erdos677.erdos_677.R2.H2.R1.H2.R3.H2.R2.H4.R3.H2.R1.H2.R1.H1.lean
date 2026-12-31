import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1

-- Credit: @KoukiHama
/-! A residue test for many odd-prime symbols with arbitrarily large
orders of contact. The input is a common local parameter of order r,
with unit part w. The units A and B may be signed. -/
namespace SignParam
open Finset

def v (p x : ℕ) := x.factorization p
def u (p x : ℕ) := x / p^(v p x)
def h (p a b : ℕ) :=
  jacobiSym (-1) p^(v p a * v p b) * jacobiSym (u p a) p^(v p b) *
    jacobiSym (u p b) p^(v p a)

theorem read_unit {p r a x : ℕ} (hp : Nat.Prime p) (d : ¬p∣a) (e : x=p^r*a) :
    v p x=r ∧ u p x=a := by
  have nz : a ≠ 0 := by intro z;rw [z] at d;exact d (dvd_zero p)
  have t : v p x = r := by
    unfold v
    rw [e,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) nz]
    change (p^r).factorization p + a.factorization p = r
    rw [Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd d,add_zero]
  exact ⟨t,by rw [u,t,e,Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]⟩

theorem parity_power (x : ℤ) (hx : x^2 = 1) (n : ℕ) : x^(n*n)=x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)*(n+1)=n*n+2*n+1 by ring,pow_succ,pow_add,pow_mul x 2,hx,
      one_pow,mul_one,ih,pow_succ]

theorem edge (p a b r i j : ℕ) (A B w : ℤ)
    (inv : w.gcd p=1)
    (va : v p a=r*i) (vb : v p b=r*j)
    (ua : (u p a:ℤ) % p=(w^i*A)%p) (ub : (u p b:ℤ) % p=(w^j*B)%p) :
    h p a b = jacobiSym ((-1)^(i*j)*A^j*B^i) p ^ r := by
  have t : jacobiSym (-1) p^2=1 := jacobiSym.sq_one (by simp)
  have s : jacobiSym w p^2=1 := jacobiSym.sq_one inv
  rw [h,va,vb,jacobiSym.mod_left' ua,jacobiSym.mod_left' ub]
  simp only [jacobiSym.mul_left,jacobiSym.pow_left,mul_pow,← pow_mul]
  have minus : jacobiSym (-1) p^(r*i*(r*j))=jacobiSym (-1) p^(i*j*r) := by
    rw [show r*i*(r*j)=r*r*(i*j) by ring,pow_mul,parity_power _ t,←pow_mul,
      mul_comm r]
  have unit : jacobiSym w p^(i*(r*j)) * jacobiSym w p^(j*(r*i)) = 1 := by
    rw [←pow_add,show i*(r*j)+j*(r*i)=2*(i*r*j) by ring,pow_mul,s,one_pow]
  rw [minus]
  calc
    _ = (jacobiSym w p^(i*(r*j)) * jacobiSym w p^(j*(r*i))) *
        (jacobiSym (-1) p^(i*j*r) * jacobiSym A p^(j*r) * jacobiSym B p^(i*r)) := by ring
    _ = _ := by rw [unit,one_mul]

theorem jprod (p : ℕ) (s : Finset ℕ) (f : ℕ → ℤ) :
    ∏ i ∈ s, jacobiSym (f i) p = jacobiSym (∏ i ∈ s, f i) p := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,jacobiSym.one_left]
  | @insert a s ha ih => rw [prod_insert ha,prod_insert ha,ih,jacobiSym.mul_left]

theorem contact (p r mask d : ℕ) (L I : ℕ → ℕ) (U : ℕ → ℤ) (w z C : ℤ)
    (inv : w.gcd p=1) (iv : z.gcd p=1)
    (data : ∀ i < d, v p (L i)=r*I i ∧
      (u p (L i):ℤ)%p=(w^(I i)*U i)%p)
    (sq : (∏ i ∈ range d, ∏ j ∈ range (i+1), if mask.testBit (i*(i+1)/2+j) then
       (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)) % p=(z^2*C)%p) :
    (∏ i ∈ range d, ∏ j ∈ range (i+1),
      if mask.testBit (i*(i+1)/2+j) then h p (L i) (L j) else 1)=jacobiSym C p ^ r := by
  let M := fun i j : ℕ => if mask.testBit (i*(i+1)/2+j) then
       (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ)
  calc
    _ = ∏ i ∈ range d, ∏ j ∈ range (i+1), jacobiSym (M i j) p ^ r := by
      refine prod_congr rfl (fun i hi => prod_congr rfl (fun j hj => ?_))
      have a := data i (mem_range.mp hi)
      have b := data j (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) (mem_range.mp hi))
      unfold M
      split
      · exact edge p _ _ r _ _ _ _ w inv a.1 b.1 a.2 b.2
      · rw [jacobiSym.one_left,one_pow]
    _ = jacobiSym (∏ i ∈ range d, ∏ j ∈ range (i+1), M i j) p ^ r := by
      simp only [prod_pow,jprod]
    _ = _ := by rw [jacobiSym.mod_left' sq,jacobiSym.mul_left,jacobiSym.sq_one' iv,one_mul]

theorem general :
  ∀ (p r mask d : ℕ) (L I : ℕ → ℕ) (U : ℕ → ℤ) (w z C : ℤ),
    Nat.Prime p → w.gcd p=1 → z.gcd p=1 →
    (∀ i<d, ∃ a : ℕ, L i=p^(r*I i)*a ∧ ¬p∣a ∧
      (a:ℤ)%p=(w^(I i)*U i)%p) →
    (∏ i ∈ range d, ∏ j ∈ range (i+1), if mask.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=(z^2*C)%p →
    (∏ i ∈ range d, ∏ j ∈ range (i+1),
      if mask.testBit (i*(i+1)/2+j) then h p (L i) (L j) else 1) = jacobiSym C p ^ r := by
  intro p r mask d L I U w z C hp inv iv dat sq
  refine contact p r mask d L I U w z C inv iv ?_ sq
  intro i hi
  obtain ⟨a,eq,nd,unit⟩ := dat i hi
  obtain ⟨v1,u1⟩ := read_unit hp nd eq
  exact ⟨v1,by rw [u1];exact unit⟩
end SignParam

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1.H1 := by
  exact SignParam.general
