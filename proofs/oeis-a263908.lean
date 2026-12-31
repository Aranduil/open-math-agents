import OMAStatements.S_oeis_a263908

open OMA.S_oeis_a263908 PowerSeries

namespace A263908Proof

abbrev Row := Fin 5 → Fin 2
abbrev St := Fin 5 → Fin 3

open Finset

-- Append one row. Twice the former residue plus a bit equals
-- the new residue precisely when the former is bit minus new.
def castR (r : Row) : St := fun j => ⟨(r j).val,by have := (r j).isLt;omega⟩
def T (f : St → ℤ) (s : St) : ℤ :=
  ∑ r ∈ univ.filter (fun r : Row => rowVal r % 3 = 1), f (castR r - s)

def G (m : ℕ) (s : St) : ℤ :=
  ((univ.filter fun B : Fin m → Row =>
    (∀ i, rowVal (B i) % 3 = 1) ∧ ∀ j, colVal B j % 3 = (s j).val).card : ℕ)

lemma col {m : ℕ} (B : Fin m → Row) (r : Row) (s : St) (j : Fin 5) :
    colVal (Fin.snoc B r : Fin (m+1) → Row) j % 3 = (s j).val ↔
    colVal B j % 3 = ((castR r - s) j).val := by
  have h : colVal (Fin.snoc B r : Fin (m+1) → Row) j = colVal B j * 2 + (r j).val := by
    unfold colVal
    rw [Fin.sum_univ_castSucc,Fin.snoc_last,sum_mul]
    simp only [Fin.val_last,Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc,Fin.val_castSucc,show m-i.val=m-1-i.val+1 by omega,pow_succ,mul_assoc]
  rw [h]
  have := (s j).isLt
  simp only [Pi.sub_apply,Fin.sub_def,castR]
  omega

lemma step (m) (s) : G (m+1) s = T (G m) s := by
  unfold G T
  rw [card_filter,← (Fin.snocEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type,
    sum_filter,Nat.cast_sum]
  congr 1
  funext r
  simp only [Nat.cast_sum,card_filter,Fin.snocEquiv,Equiv.coe_fn_mk,
    Fin.forall_fin_succ' (n := m),Fin.snoc_last,Fin.snoc_castSucc,col]
  by_cases h : rowVal r % 3 = 1 <;> simp [h]

lemma base (s) : G 0 s = if s=0 then 1 else 0 := by
  have e : (∀ j, 0 = (s j).val) ↔ s=0 := by
    exact ⟨fun h => funext fun j => Fin.ext (h j).symm,by rintro rfl; simp⟩
  simp [G,colVal,e]; split <;> simp

def idx (s : St) : ℕ := 81 * (s 0).val + 27 * (s 1).val + 9 * (s 2).val + 3 * (s 3).val + (s 4).val

-- Each state has one of a few coefficient vectors. The finite checks below
-- certify the start vector and the eigenvalue equation for adding two rows.
def code : List ℕ := [0,1,0,0,0,2,2,0,0,1,0,0,0,1,0,0,0,3,0,0,3,2,0,0,0,3,0,0,0,2,4,0,0,0,2,0,0,1,0,0,0,2,2,0,0,2,0,0,0,2,0,0,0,5,2,0,0,0,2,0,0,0,5,0,0,3,2,0,0,0,3,0,0,3,0,0,0,5,5,0,0,1,0,0,0,1,0,0,0,3,0,0,6,1,0,0,0,6,0,0,6,0,0,0,3,3,0,0,0,1,0,0,0,2,2,0,0,1,0,0,0,1,0,0,0,3,0,0,3,2,0,0,0,3,0,0,0,3,2,0,0,0,3,0,0,6,0,0,0,3,3,0,0,3,0,0,0,3,0,0,0,7,0,0,3,2,0,0,0,3,0,0,6,0,0,0,3,3,0,0,3,0,0,0,3,0,0,0,7,2,0,0,0,2,0,0,0,5,0,0,3,2,0,0,0,3,0,0,3,0,0,0,5,5,0,0,0,3,0,0,0,5,5,0,0,3,0,0,0,3,0,0,0,7,0,0,7,5,0,0,0,7,0]
def W (s : St) : Fin 4 → ℤ :=
  match code.getD (idx s) 0 with
  | 0 => ![0,0,0,0]
  | 1 => ![10,31,29,11]
  | 2 => ![-14,-5,8,11]
  | 3 => ![-2,-5,-4,11]
  | 4 => ![100,-50,20,11]
  | 5 => ![10,4,-25,11]
  | 6 => ![4,-32,17,11]
  | _ => ![4,22,-37,11]
def L : Fin 4 → ℤ := ![4,13,31,121]

lemma init : ∀ s, 81 * T (fun r => if r=0 then 1 else 0) s = ∑ i, W s i := by
  decide +kernel

set_option maxHeartbeats 1200000 in
lemma ev : ∀ i s, T (T (fun x => W x i)) s = L i * W s i := by
  decide +kernel

lemma spec (k) (s) : 81 * G (2*k+1) s = ∑ i, L i ^ k * W s i := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,pow_zero,one_mul,step,show G 0 = _ from funext base]
    exact init s
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega,step,show G (2*k+1+1) = _ from funext (step _)]
    simp only [pow_succ,mul_assoc,← ev]
    simp only [T,mul_sum,ih]
    conv_rhs => rw [sum_comm]
    refine Finset.sum_congr (by rfl) ?_
    intro r hr
    rw [sum_comm]

theorem closed (n : ℕ) :
    81 * (a n : ℤ) = 5 * 2 ^ (1 + 2 * n) + 11 ^ (1 + 2 * n) + 31 * 13 ^ n + 29 * 31 ^ n := by
  have h := spec n 1
  rw [show G (2*n+1) 1 = (a n : ℤ) by rfl,Fin.sum_univ_four,
     show W 1 = ![10,31,29,11] by rfl] at h
  simp [L] at h
  rw [pow_add,pow_add,pow_mul,pow_mul]
  norm_num
  linarith only [h]

end A263908Proof

open A263908Proof

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a263908.main := by
  refine ⟨?_,fun n _ => closed n⟩
  have hc := closed
  generalize a = f at *
  have v := And.intro (hc 1) (And.intro (hc 2) (And.intro (hc 3) (hc 4)))
  norm_num at v
  ring_nf
  ext (_|_|_|_|_|k) <;> simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_mul_C,coeff_X_pow,coeff_X,coeff_X_pow_mul',coeff_mk] <;> simp
  all_goals try linarith only [v]
  have h1 := hc (k+1)
  have h2 := hc (k+2)
  have h3 := hc (k+3)
  have h4 := hc (k+4)
  have h5 := hc (k+5)
  norm_num [mul_add,pow_add] at h1 h2 h3 h4 h5
  linarith
