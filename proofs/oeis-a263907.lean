import OMAStatements.S_oeis_a263907

open OMA.S_oeis_a263907 PowerSeries

namespace A263907Proof

abbrev Row := Fin 4 → Fin 2
abbrev St := Fin 4 → Fin 3

open Finset

-- Append one row. Twice the former residue plus a bit equals
-- the new residue precisely when the former is bit minus new.
def castR (r : Row) : St := fun j => ⟨(r j).val,by have := (r j).isLt;omega⟩
def T (f : St → ℤ) (s : St) : ℤ :=
  ∑ r ∈ univ.filter (fun r : Row => rowVal r % 3 = 1), f (castR r - s)

def G (m : ℕ) (s : St) : ℤ :=
  ((univ.filter fun B : Fin m → Row =>
    (∀ i, rowVal (B i) % 3 = 1) ∧ ∀ j, colVal B j % 3 = (s j).val).card : ℕ)

lemma col {m : ℕ} (B : Fin m → Row) (r : Row) (s : St) (j : Fin 4) :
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

def idx (s : St) : ℕ := 27 * (s 0).val + 9 * (s 1).val + 3 * (s 2).val + (s 3).val

-- Each state has one of a few coefficient vectors. The finite checks below
-- certify the start vector and the eigenvalue equation for adding two rows.
def code : List ℕ := [0,1,1,1,2,1,1,1,2,1,1,2,2,1,1,1,3,1,1,2,1,1,1,3,2,1,1,1,2,1,1,1,3,2,1,1,2,1,1,1,4,1,1,1,4,1,1,3,3,1,1,1,4,1,1,1,2,2,1,1,1,3,1,1,3,1,1,1,4,3,1,1,2,1,1,1,4,1,1,1,4]
def W (s : St) : Fin 4 → ℤ :=
  match code.getD (idx s) 0 with
  | 0 => ![6,12,8,1]
  | 1 => ![0,0,0,0]
  | 2 => ![0,-3,2,1]
  | 3 => ![-3,3,-1,1]
  | _ => ![3,0,-4,1]
def L : Fin 4 → ℤ := ![1,4,7,25]

lemma init : ∀ s, 27 * (if s=(0:St) then (1:ℤ) else 0) = ∑ i, W s i := by
  decide +kernel

set_option maxHeartbeats 1200000 in
lemma ev : ∀ i s, T (T (fun x => W x i)) s = L i * W s i := by
  decide +kernel

lemma spec (k) (s) : 27 * G (2*k) s = ∑ i, L i ^ k * W s i := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.mul_zero,pow_zero,one_mul,show G 0 = _ from funext base]
    exact init s
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,step,show G (2*k+1) = _ from funext (step _)]
    simp only [pow_succ,mul_assoc,← ev]
    simp only [T,mul_sum,ih]
    conv_rhs => rw [sum_comm]
    refine Finset.sum_congr (by rfl) ?_
    intro r hr
    rw [sum_comm]

theorem closed (n : ℕ) : 27 * (a n : ℤ) = 3 - 4 * 7 ^ (1 + n) + 25 ^ (1 + n) := by
  have h := spec (1+n) 1
  rw [show 2*(1+n)=2*n+2 by omega,show G (2*n+2) 1 = (a n : ℤ) by rfl,Fin.sum_univ_four] at h
  rw [show W 1 = ![3,0,-4,1] by rfl] at h
  simp [L] at h
  linarith only [h]

end A263907Proof

open A263907Proof

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a263907.main := by
  refine ⟨?_,fun n _ => closed n⟩
  have hc := closed
  generalize a = f at *
  have v := And.intro (hc 1) (And.intro (hc 2) (hc 3))
  norm_num at v
  ring_nf
  ext (_|_|_|_|k) <;> simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_mul_C,coeff_X,coeff_X_pow_mul',coeff_mk] <;> simp
  all_goals try linarith only [v]
  have h1 := hc (k+1)
  have h2 := hc (k+2)
  have h3 := hc (k+3)
  have h4 := hc (k+4)
  norm_num [mul_add,pow_add] at h1 h2 h3 h4
  linarith
