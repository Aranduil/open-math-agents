import OMAReductions.R_Erdos128_erdos_128_R10_H1_R1
import Mathlib

/-! Complete spectral five-negative classification for pentagon-free graphs. All contact, Schur, finite maximal-clique, shorter odd-cycle and C5 map certificates are replayed by the Lean kernel. No external runtime certificate oracle. -/
-- Credit: @damred; independent exact finite classification, no claim of publication priority.

/- Module ErdosSpectralForm -/
section
/- Identifying the actual number of negative eigenvalues, with multiplicity, with the
negative index of the adjacency quadratic form. This allows finite negative witnesses to
certify genuine spectral exclusions by the min-max characterization. -/
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem qeval (A:Matrix V V ℝ)(x:V→ℝ):A.toQuadraticForm' x=x ⬝ᵥ A *ᵥ x:=by
 rw[Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply']
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem negative_eigenvalue_count (A:Matrix V V ℝ)(h:A.IsHermitian):
 sigNeg A.toQuadraticForm'={i|h.eigenvalues i<0}.ncard:=by
 let U:Matrix V V ℝ:=h.eigenvectorUnitary
 have starU:star U=U.transpose:=Matrix.conjTranspose_eq_transpose_of_trivial U
 have inv1:Uᵀ*U=1:=by rw[←starU];exact Unitary.coe_star_mul_self h.eigenvectorUnitary
 have inv2:U*Uᵀ=1:=by rw[←starU];exact Unitary.coe_mul_star_self h.eigenvectorUnitary
 let isom:(V→ℝ)≃ₗ[ℝ](V→ℝ):=LinearEquiv.ofLinearMap U.mulVecLin Uᵀ.mulVecLin
   (by rw[←Matrix.mulVecLin_mul,inv2];simp) (by rw[←Matrix.mulVecLin_mul,inv1];simp)
 have diag:Uᵀ*A*U=diagonal h.eigenvalues:=by
   have e:=h.conjStarAlgAut_star_eigenvectorUnitary
   rw[Unitary.conjStarAlgAut_star_apply]at e
   simpa only[←starU,RCLike.ofReal_real_eq_id,Function.id_comp] using e
 let w:=weightedSumSquares ℝ h.eigenvalues
 have ident:w.IsometryEquiv A.toQuadraticForm':=
  {toLinearEquiv:=isom
   map_app':=by
    intro x
    change A.toQuadraticForm' (U*ᵥ x)=w x
    rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec U x (A*ᵥ (U*ᵥ x)),mulVec_mulVec,mulVec_mulVec,diag]
    unfold w;rw[weightedSumSquares_apply];unfold dotProduct
    apply sum_congr rfl;intro i _
    simp only[Matrix.mulVec_diagonal,smul_eq_mul];ring}
 exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨ident.symm⟩
end ErdosSparseInertia
end

/- Module ErdosSpectralWitness -/
section
/- An exact negative-definite witness yields a lower bound for the count of strictly negative
eigenvalues, including multiplicity. For real matrices this is an ordinary min-max argument. -/
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem countWitness {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))(hn:∀x:Fin k→ℝ,x≠0→A.toQuadraticForm' (L x)<0):
 k≤{i|h.eigenvalues i<0}.ncard:=by
 rw[←negative_eigenvalue_count]
 have inj:Function.Injective L:=by
   intro x y he
   by_contra ne
   have n:=hn (x-y) (sub_ne_zero.mpr ne)
   rw[map_sub,he,sub_self,map_zero]at n
   exact lt_irrefl _ n
 let B:=LinearEquiv.ofInjective L inj
 have dim:Module.finrank ℝ (LinearMap.range L)=k:=by
   rw[←B.finrank_eq,Module.finrank_pi,Fintype.card_fin]
 have ok:((-A.toQuadraticForm').restrict (LinearMap.range L)).PosDef:=by
  intro x hx;obtain ⟨z,hz⟩:=x.2
  have nz:z≠0:=by
   intro e;rw[e,map_zero]at hz;exact hx (Subtype.ext hz.symm)
  change 0< -A.toQuadraticForm' x.val
  rw[←hz];exact neg_pos.mpr (hn z nz)
 rw[←dim];exact le_sigNeg_of_negDef A.toQuadraticForm' ok
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem formCongr {k:Type*}[Fintype k][DecidableEq k](A:Matrix V V ℝ)(B:Matrix V k ℝ)(x:k→ℝ):
 A.toQuadraticForm' (B *ᵥ x)=x ⬝ᵥ (Bᵀ*A*B) *ᵥ x:=by
 rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec B x (A*ᵥ (B*ᵥ x)),mulVec_mulVec,mulVec_mulVec]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem countMatrix {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(B:Matrix V (Fin k) ℝ)
 (hn:∀x:Fin k→ℝ,x≠0→x ⬝ᵥ (Bᵀ*A*B) *ᵥ x<0):k≤{i|h.eigenvalues i<0}.ncard:=by
 apply countWitness A h B.mulVecLin
 intro x hx;simpa only[Matrix.mulVecLin_apply,formCongr] using hn x hx
end ErdosSparseInertia
end

/- Module ErdosSpectralSchur -/
section
/- An actual spectral-index bound makes the entire Schur remainder positive semidefinite,
not merely its listed diagonal or minor samples. No classification oracle is assumed. -/
namespace ErdosSparseInertia
open Finset Matrix
variable {V:Type*}[Fintype V][DecidableEq V]
omit [DecidableEq V] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem symmForm(A:Matrix V V ℝ)(h:A.IsHermitian)(x y:V→ℝ):
 x ⬝ᵥ A *ᵥ y=y ⬝ᵥ A *ᵥ x:=by
 simpa only[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq] using dotProduct_transpose_mulVec A x y
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def extend {k:ℕ}(L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))(y:V→ℝ):
 (Fin (k+1)→ℝ)→ₗ[ℝ](V→ℝ) where
 toFun u:=u 0 • y+L (fun i=>u i.succ)
 map_add' u v:=by
  change (u 0+v 0) • y+L ((fun i=>u i.succ)+(fun i=>v i.succ))=_
  rw[add_smul,map_add];abel
 map_smul' r u:=by
  change (r*u 0) • y+L (r • (fun i=>u i.succ))=r • (u 0 • y+L (fun i=>u i.succ))
  rw[mul_smul,map_smul,smul_add]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem saturated {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (cap:{i|h.eigenvalues i<0}.ncard≤k)(L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))
 (neg:∀x:Fin k→ℝ,x≠0→A.toQuadraticForm' (L x)<0)(y:V→ℝ)(orth:∀x,(L x) ⬝ᵥ A *ᵥ y=0):0≤y ⬝ᵥ A *ᵥ y:=by
 by_contra! ny
 suffices lower:k+1≤{i|h.eigenvalues i<0}.ncard by omega
 apply countWitness A h (extend L y)
 intro u nz
 let v:Fin k→ℝ:=fun i=>u i.succ
 change A.toQuadraticForm' (u 0 • y+L v)<0
 rw[qeval,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,smul_dotProduct,dotProduct_smul,
    dotProduct_smul,smul_dotProduct,orth,symmForm A h y (L v),orth]
 simp only[smul_eq_mul,mul_zero,zero_add,add_zero]
 by_cases zv:v=0
 · have nu:u 0≠0:=by
    intro e;apply nz;funext i;refine Fin.cases (by simpa using e) (fun j=>?_) i
    exact congrFun zv j
   rw[zv,map_zero,zero_dotProduct,add_zero]
   nlinarith only[mul_neg_of_pos_of_neg (sq_pos_of_ne_zero nu) ny]
 · have ng:=neg v zv;rw[qeval]at ng
   nlinarith only[ng,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u 0)) ny.le]
variable {m:Type*}[Fintype m][DecidableEq m]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem schurPSD {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(T:Matrix V m ℝ)
 (K:Matrix m m ℝ)(inv:(Tᵀ*A*T)*K=1)(W:Matrix m (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤k)(x:V→ℝ):
 0≤x ⬝ᵥ (A-A*T*K*Tᵀ*A) *ᵥ x:=by
 let P:Matrix V V ℝ:=1-T*K*Tᵀ*A
 have ort:Tᵀ*A*P=0:=by
  unfold P;rw[Matrix.mul_sub,Matrix.mul_one]
  have v:(Tᵀ*A)*(T*K*Tᵀ*A)=((Tᵀ*A*T)*K)*(Tᵀ*A):=by simp only[Matrix.mul_assoc]
  rw[v,inv,Matrix.one_mul,sub_self]
 have full:A*P=A-A*T*K*Tᵀ*A:=by unfold P;rw[Matrix.mul_sub,Matrix.mul_one];simp only[Matrix.mul_assoc]
 have pt:Pᵀ*A*P=A*P:=by
  change (1-T*K*Tᵀ*A)ᵀ*A*P=A*P
  rw[Matrix.transpose_sub,Matrix.transpose_one,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]
  have z:(T*K*Tᵀ*A)ᵀ*A*P=0:=by
    simp only[Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
     _=(Aᵀ*T*Kᵀ)*(Tᵀ*A*P):=by simp only[Matrix.mul_assoc]
     _=0:=by rw[ort,Matrix.mul_zero]
  rw[z,sub_zero]
 have nw:∀u:Fin k→ℝ,u≠0→A.toQuadraticForm' ((T*W).mulVecLin u)<0:=by
  intro u un;rw[Matrix.mulVecLin_apply,formCongr]
  simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using neg u un
 have ow:∀u,(T*W).mulVecLin u ⬝ᵥ A *ᵥ (P *ᵥ x)=0:=by
  intro u
  rw[Matrix.mulVecLin_apply,dotProduct_comm,←dotProduct_transpose_mulVec (T*W) u,
     mulVec_mulVec,mulVec_mulVec,Matrix.transpose_mul]
  have z:Wᵀ*Tᵀ*A*P=0:=by rw[show Wᵀ*Tᵀ*A*P=Wᵀ*(Tᵀ*A*P) by simp only[Matrix.mul_assoc],ort,Matrix.mul_zero]
  rw[z,Matrix.zero_mulVec,dotProduct_zero]
 have ok:=saturated A h cap _ nw _ ow
 rw[←qeval,formCongr,pt,full]at ok
 exact ok
end ErdosSparseInertia
end

/- Module ErdosSchurTwinsBase -/
section
/- # Repeated contact columns in a positive semidefinite Schur complement
For a finite real symmetric form, a vector of zero squared norm is orthogonal to everything.
In a zero-diagonal graph matrix a repeated contact therefore gives identical rows whenever the
two external vertices are nonadjacent. This is the order-independent folding step. -/
namespace SchurTwins
open Finset
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def form (K:V→V→ℝ) (x y:V→ℝ) := ∑i,∑j,x i*K i j*y j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma left (K:V→V→ℝ) (x y z:V→ℝ) (r:ℝ) :
  form K (fun i=>x i+r*y i) z=form K x z+r*form K y z:=by
  unfold form
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _;ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma symmetric (K:V→V→ℝ) (h:∀i j,K i j=K j i) (x y:V→ℝ):
  form K x y=form K y x:=by
  unfold form;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;rw [h j i];ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma right (K:V→V→ℝ) (h:∀i j,K i j=K j i) (x y z:V→ℝ) (r:ℝ):
  form K z (fun i=>x i+r*y i)=form K z x+r*form K z y:=by
  rw [symmetric K h z _,left,symmetric K h x z,symmetric K h y z]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem null_orthogonal (K:V→V→ℝ) (hs:∀i j,K i j=K j i)
  (pos:∀x,0≤form K x x) (x y:V→ℝ) (hn:form K x x=0):form K x y=0:=by
  by_contra hnz
  let r:= -(form K y y+1)/(2*form K x y)
  have he:0≤form K (fun i=>y i+r*x i) (fun i=>y i+r*x i):=pos _
  rw [left,right _ hs,right _ hs,hn,symmetric K hs y x] at he
  have no:2*form K x y≠0:=mul_ne_zero (by norm_num) hnz
  have hr:r*(2*form K x y)= -(form K y y+1):=div_mul_cancel₀ _ no
  nlinarith only [he,hr]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def point [DecidableEq V] (i j:V):ℝ:=if i=j then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private lemma on_points [DecidableEq V] (K:V→V→ℝ) (i j:V):form K (point i) (point j)=K i j:=by
  unfold form point
  simp [ite_mul,mul_ite]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem duplicate (K:V→V→ℝ) (hs:∀i j,K i j=K j i) (pos:∀x,0≤form K x x)
    (u v:V) (h1:K u u=K u v) (h2:K u v=K v v):∀w,K u w=K v w:=by
  classical
  let z:= fun i=>point u i+(-1:ℝ)*point v i
  have hz:form K z z=0:=by
    dsimp [z];rw [left,right _ hs,right _ hs]
    simp only [on_points];rw [hs v u,h1,h2];ring
  intro w
  have e:=null_orthogonal K hs pos z (point w) hz
  dsimp [z] at e;rw [left,on_points,on_points] at e;linarith
/- `P (c i) (c j)` can be the contact block `cᵢᵀ B⁻¹ cⱼ`. No rank hypothesis is
needed beyond semidefiniteness of its remainder. -/
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem contact_twins {T:Type*} (A:V→V→ℝ) (c:V→T) (P:T→T→ℝ)
    (s:∀i j,A i j-P (c i) (c j)=A j i-P (c j) (c i))
    (positive:∀x,0≤form (fun i j=>A i j-P (c i) (c j)) x x)
    (u v:V) (h:c u=c v) (a:A u u=0) (b:A u v=0) (d:A v v=0):∀w,A u w=A v w:=by
  let K:=fun i j=>A i j-P (c i) (c j)
  have one:K u u=K u v:=by simp [K,h,a,b]
  have two:K u v=K v v:=by simp [K,h,b,d]
  intro w
  have eq:=duplicate K s positive u v one two w
  dsimp [K] at eq;rw [h] at eq;linarith
end SchurTwins
end

/- Module ErdosP10 -/
section
/- An induced ten-vertex path supplies five negative directions for the actual adjacency
spectrum. Only a 10-by-5 integer witness and ordinary congruence are used. -/
namespace ErdosSparseInertia
open Finset Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pathZ(i j:Fin 10):ℤ:=if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def witnessZ(i:Fin 10)(k:Fin 5):ℤ:=if i.val%2=0 then (if i.val/2=k.val then 1 else 0)
 else if k.val ≤ i.val/2 then (if (i.val/2-k.val)%2=0 then -1 else 1) else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def P:Matrix (Fin 10) (Fin 10) ℤ:=pathZ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def W:Matrix (Fin 10) (Fin 5) ℤ:=witnessZ
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem finiteCertificate:W.transpose*P*W=diagonal (fun _:Fin 5=>(-2:ℤ)):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def realMat {n m:Type*}(A:Matrix n m ℤ):Matrix n m ℝ:=fun i j=>(A i j:ℝ)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem realMul {m n o:Type*}[Fintype n](X:Matrix m n ℤ)(Y:Matrix n o ℤ):realMat (X*Y)=realMat X*realMat Y:=by
 ext i j;simp [realMat,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem realCert:(realMat W).transpose*realMat P*realMat W=diagonal (fun _:Fin 5=>(-2:ℝ)):=by
 have h:=congrArg realMat finiteCertificate
 rw[realMul,realMul]at h
 change (realMat W).transpose*realMat P*realMat W=realMat (diagonal (fun _:Fin 5=>(-2:ℤ))) at h
 refine h.trans ?_
 ext i j;by_cases eq:i=j <;> simp [realMat,Matrix.diagonal,eq]
variable {V:Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def columns{n:ℕ}(e:Fin n→V):Matrix V (Fin n) ℝ:=fun v i=>if v=e i then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem principal{n:ℕ}(e:Fin n→V)(A:Matrix V V ℝ):
 (columns e).transpose*A*columns e=A.submatrix e e:=by
 ext i j;simp [Matrix.mul_apply,columns,Matrix.transpose_apply,mul_ite,ite_mul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem neg2(x:Fin 5→ℝ)(hx:x≠0):x ⬝ᵥ (diagonal (fun _:Fin 5=>(-2:ℝ))) *ᵥ x<0:=by
 have ne:∃i,x i≠0:=by by_contra! h;exact hx (funext h)
 obtain ⟨i,hi⟩:=ne
 have gt:0<∑j,x j^2:=sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
 have eq:x ⬝ᵥ diagonal (fun _:Fin 5=>(-2:ℝ)) *ᵥ x=(-2)*∑j,x j^2:=by
  unfold dotProduct;rw[mul_sum];apply sum_congr rfl;intro j _
  rw[mulVec_diagonal];ring
 rw[eq];linarith
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem path10_count(A:Matrix V V ℝ)(h:A.IsHermitian)(e:Fin 10→V)(ind:A.submatrix e e=realMat P):
 5≤{i|h.eigenvalues i<0}.ncard:=by
 let J:=columns e
 let B:=realMat W
 apply countMatrix A h (J*B)
 intro x hx
 have pc:Jᵀ*A*J=realMat P:=(principal e A).trans ind
 have cert:(J*B)ᵀ*A*(J*B)=diagonal (fun _:Fin 5=>(-2:ℝ)):=by
  have e:=congrArg (fun M=>Bᵀ*M*B) pc
  have t:(J*B)ᵀ*A*(J*B)=Bᵀ*realMat P*B:=by simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using e
  exact t.trans realCert
 rw[cert];exact neg2 x hx
end ErdosSparseInertia
end

/- Module ErdosSpectralTwins -/
section
/- Genuine finite spectral-index hypotheses imply the structural contact-twin rule. This is
the step that permits the finite contact graph to stand for graphs of arbitrary order. -/
namespace ErdosSparseInertia
open Matrix Finset SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowsMul{a b d:Type*}[Fintype b](M:Matrix a b ℝ)(N:Matrix b d ℝ){u v:a}
 (same:M u=M v):(M*N) u=(M*N) v:=by
 funext w
 exact congrArg (fun x:b→ℝ=>x ⬝ᵥ fun j=>N j w) same
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dotted{a:Type*}[Fintype a](M:Matrix a a ℝ)(x y:a→ℝ):
 SchurTwins.form M x y=x ⬝ᵥ M *ᵥ y:=by
 unfold SchurTwins.form dotProduct mulVec
 apply sum_congr rfl;intro i _
 change ∑j,x i*M i j*y j=x i*(∑j,M i j*y j)
 rw[mul_sum];simp only[mul_assoc]
variable {a b:Type*}[Fintype a][DecidableEq a][Fintype b][DecidableEq b]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem spectralTwins{k:ℕ}(A:Matrix a a ℝ)(h:A.IsHermitian)(T:Matrix a b ℝ)
 (K:Matrix b b ℝ)(ks:Kᵀ=K)(inv:(Tᵀ*A*T)*K=1)(W:Matrix b (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤k)(u v:a)(same:(A*T) u=(A*T) v)
 (zu:A u u=0)(zuv:A u v=0)(zv:A v v=0):A u=A v:=by
 let Q:=A*T*K*Tᵀ*A
 have atp:Aᵀ=A:=by rw[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq]
 have qtp:Qᵀ=Q:=by dsimp[Q];simp only[Matrix.transpose_mul,Matrix.transpose_transpose,ks,atp,Matrix.mul_assoc]
 have qs(i j:a):Q i j=Q j i:=congrFun (congrFun qtp j) i
 have asy(i j:a):A i j=A j i:=congrFun (congrFun atp j) i
 have qr:Q u=Q v:=rowsMul _ _ (rowsMul _ _ (rowsMul _ _ same))
 have ps(x:a→ℝ):0≤SchurTwins.form (A-Q) x x:=by
  rw[dotted];exact schurPSD A h T K inv W neg cap x
 have ss(i j:a):(A-Q) i j=(A-Q) j i:=by change A i j-Q i j=A j i-Q j i;rw[asy i j,qs i j]
 have a0:(A-Q) u u=(A-Q) u v:=by change A u u-Q u u=A u v-Q u v;rw[zu,zuv,congrFun qr u,qs v u]
 have a1:(A-Q) u v=(A-Q) v v:=by change A u v-Q u v=A v v-Q v v;rw[zuv,zv,congrFun qr v]
 have fold:=SchurTwins.duplicate (A-Q) ss ps u v a0 a1
 funext w
 have e:=fold w;change A u w-Q u w=A v w-Q v w at e
 rw[congrFun qr w] at e;linarith

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem gateContacts{n:ℕ}(G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→a)(u v:a)
 (ct:∀j,G.Adj u (e j) ↔ G.Adj v (e j)):
 ((G.adjMatrix ℝ)*columns e) u=((G.adjMatrix ℝ)*columns e) v:=by
 funext j
 simp only[Matrix.mul_apply,columns,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,SimpleGraph.adjMatrix_apply]
 by_cases h:G.Adj u (e j)
 · simp only[if_pos h,if_pos ((ct j).mp h)]
 · simp only[if_neg h,if_neg (mt (ct j).mpr h)]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem graphContactTwins{n k:ℕ}(G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→a)(K:Matrix (Fin n) (Fin n) ℝ)
 (ks:Kᵀ=K)(inv:((columns e)ᵀ*(G.adjMatrix ℝ)*columns e)*K=1)(W:Matrix (Fin n) (Fin k) ℝ)
 (negative:∀x:Fin k→ℝ,x≠0→x ⬝ᵥ (Wᵀ*((columns e)ᵀ*(G.adjMatrix ℝ)*columns e)*W) *ᵥ x<0)
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤k)(u v:a)
 (ct:∀j,G.Adj u (e j) ↔ G.Adj v (e j))(uv:¬G.Adj u v):∀w,G.Adj u w ↔ G.Adj v w:=by
 have h:=spectralTwins (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (columns e) K ks inv W negative cap u v (gateContacts G e u v ct) (by simp) (by simp[SimpleGraph.adjMatrix_apply,uv]) (by simp)
 intro w;have eq:=congrFun h w
 by_cases a:G.Adj u w <;> by_cases b:G.Adj v w <;> simp_all [SimpleGraph.adjMatrix_apply]
end ErdosSparseInertia
end

/- Module ErdosShortestOdd -/
section
/- A genuinely shortest odd closed walk is chordless away from the seam. The proof uses
two shorter closed walks, so no shortest-cycle or simplicity lemma is an unproved assumption. -/
namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def OddLength(n:ℕ):Prop:=Odd n ∧ ∃v:V,∃p:G.Walk v v,p.length=n
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem existsMinimal (h:¬G.Colorable 2):∃v:V,∃p:G.Walk v v,Odd p.length ∧ ∀n,OddLength G n→p.length≤n:=by
 classical
 rw[SimpleGraph.two_colorable_iff_forall_loop_even]at h
 push Not at h
 obtain ⟨v,p,he⟩:=h
 have ex:∃n,OddLength G n:=⟨p.length,Nat.not_even_iff_odd.mp he,v,p,rfl⟩
 obtain ⟨odd,u,w,hw⟩:=Nat.find_spec ex
 refine ⟨u,w,hw ▸ odd,?_⟩
 intro n hn;rw[hw];exact Nat.find_min' ex hn
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem noChord {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→p.length≤n){i j:ℕ}(gap:i+1<j)(inrange:j≤p.length)(inside:j-i+1<p.length):
 ¬G.Adj (p.getVert i) (p.getVert j):=by
 intro e
 have off:i+(j-i)=j:=by omega
 have last:(p.drop i).getVert (j-i) = p.getVert j := by
   rw[drop_getVert,off]
 let a:=(((p.drop i).take (j-i)).copy rfl last).concat e.symm
 let b:=((p.take i).concat e).append (p.drop j)
 have la:a.length=j-i+1:=by simp[a,inf_eq_left.mpr (show j-i≤p.length-i by omega)]
 have lb:b.length=i+1+(p.length-j):=by simp[b,inf_eq_left.mpr (show i≤p.length by omega)]
 rcases ho with ⟨q,hq⟩
 by_cases ev:Even (j-i)
 · obtain ⟨d,hd⟩:=ev
   have oa:Odd a.length:=⟨d,by omega⟩
   have le:=hm _ ⟨oa,_,a,rfl⟩
   omega
 · have od:=Nat.not_even_iff_odd.mp ev
   obtain ⟨d,hd⟩:=od
   have ob:Odd b.length:=⟨q-d,by omega⟩
   have le:=hm _ ⟨ob,_,b,rfl⟩
   omega
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem subpath {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→p.length≤n)(hh:11≤p.length)(i j:Fin 10):
 G.Adj (p.getVert i.val) (p.getVert j.val) ↔ i.val+1=j.val ∨ j.val+1=i.val:=by
 constructor
 · intro h
   by_contra! no
   have ne:i.val≠j.val:=fun e=>G.irrefl (e ▸ h)
   rcases lt_or_gt_of_ne ne with a|a
   · exact noChord G p ho hm (by omega:i.val+1<j.val) (by omega) (by omega) h
   · exact noChord G p ho hm (by omega:j.val+1 < i.val) (by omega) (by omega) h.symm
 · rintro (eq|eq)
   · exact eq ▸ p.adj_getVert_succ (by omega:i.val<p.length)
   · exact eq ▸ (p.adj_getVert_succ (by omega:j.val<p.length)).symm
end ErdosShortestOdd
end

/- Module ErdosOddCycle -/
section
/- An actual induced cyclic vertex embedding produced by a shortest odd closed walk. -/
namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Step(n i j:ℕ):Prop:=i+1=j ∨ (i+1=n ∧ j=0)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def CycleAdj(n i j:ℕ):Prop:=Step n i j ∨ Step n j i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem distinct {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→p.length≤n){i j:ℕ}(gap:i<j)(inside:j<p.length):
 p.getVert i≠p.getVert j:=by
 intro same
 have off:i+(j-i)=j:=by omega
 have last:(p.drop i).getVert (j-i)=p.getVert i:=by rw[drop_getVert,off,same]
 let a:=((p.drop i).take (j-i)).copy rfl last
 let b:=(p.take i).append ((p.drop j).copy same.symm rfl)
 have la:a.length=j-i:=by simp[a,inf_eq_left.mpr (show j-i≤p.length-i by omega)]
 have lb:b.length=i+(p.length-j):=by simp[b,inf_eq_left.mpr (show i≤p.length by omega)]
 rcases ho with ⟨q,hq⟩
 by_cases od:Odd (j-i)
 · have le:=hm _ ⟨la ▸ od,_,a,rfl⟩;omega
 · obtain ⟨k,hk⟩:=Nat.not_odd_iff_even.mp od
   have bOdd:Odd b.length:=⟨q-k,by omega⟩
   have le:=hm _ ⟨bOdd,_,b,rfl⟩;omega
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem closedEmbedding {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→p.length≤n):
 ∃e:Fin p.length ↪ V,∀i j,G.Adj (e i) (e j) ↔ CycleAdj p.length i.val j.val:=by
 let e:Fin p.length ↪ V:=⟨fun i=>p.getVert i.val,by
   intro i j h;apply Fin.ext
   rcases lt_trichotomy i.val j.val with a|a|a
   · exact (distinct G p ho hm a j.isLt h).elim
   · exact a
   · exact (distinct G p ho hm a i.isLt h.symm).elim⟩
 refine ⟨e,fun i j=>?_⟩
 change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ _
 have forward(i j:Fin p.length)(a:Step p.length i.val j.val):G.Adj (p.getVert i.val) (p.getVert j.val):=by
   rcases a with a|⟨a,b⟩
   · exact a ▸ p.adj_getVert_succ i.isLt
   · have ed:=p.adj_getVert_succ i.isLt
     rw[a,p.getVert_length]at ed;simpa only[b,p.getVert_zero] using ed
 constructor
 · intro h
   by_contra no
   have short(i j:Fin p.length)(lt:i.val<j.val)(ea:G.Adj (p.getVert i.val) (p.getVert j.val))
    (notf:¬Step p.length i.val j.val)(notb:¬Step p.length j.val i.val):False:=by
     unfold Step at notf notb;push Not at notf notb
     exact noChord G p ho hm (by omega:i.val+1<j.val) j.isLt.le (by omega) ea
   rcases lt_trichotomy i.val j.val with a|a|a
   · exact short i j a h (fun f=>no (Or.inl f)) (fun b=>no (Or.inr b))
   · exact G.irrefl (a ▸ h)
   · exact short j i a h.symm (fun b=>no (Or.inr b)) (fun f=>no (Or.inl f))
 · rintro (f|b)
   · exact forward i j f
   · exact (forward j i b).symm
end ErdosShortestOdd
end

/- Module ErdosOddContacts -/
section
/- Necessary contact masks around a shortest odd cycle: one off-cycle vertex gives a
two-edge shortcut, and any adjacent pair gives a three-edge shortcut in either direction. -/
namespace ErdosOddContacts
open SimpleGraph ErdosShortestOdd
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def encode:{n:ℕ}→(Fin n→Bool)→ℕ
|0,_=>0
|n+1,f=>Nat.bit (f 0) (encode (n:=n) fun i=>f i.succ)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem bound{n:ℕ}(f:Fin n→Bool):encode f<2^n:=by
 induction n with
 | zero=>simp[encode]
 | succ n ih=>rw[encode,Nat.bit_lt_two_pow_succ_iff];exact ih _
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem recover{n:ℕ}(f:Fin n→Bool)(i:Fin n):(encode f).testBit i.val=f i:=by
 induction n with
 | zero=>exact i.elim0
 | succ n ih=>
    refine Fin.cases (by rw[encode];exact Nat.testBit_bit_zero _ _) (fun j=>?_) i
    rw[encode,Fin.val_succ,Nat.testBit_bit_succ];exact ih _ j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Guard(n j c d:ℕ):Prop:=∀a k:Fin n,k.val+j<n→Odd (k.val+j)→c.testBit a.val=true→d.testBit ((a.val+k.val)%n)=true→False
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n j c d:ℕ):Decidable (Guard n j c d):=by unfold Guard;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n i j:ℕ):Decidable (CycleAdj n i j):=by unfold CycleAdj Step;infer_instance
variable {V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def number{n:ℕ}(e:Fin n→V)(u:V):ℕ:=encode (fun t=>decide (G.Adj (e t) u))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem bit{n:ℕ}(e:Fin n→V)(u:V)(t:Fin n):
 (number G e u).testBit t.val=true ↔ G.Adj (e t) u:=by rw[number,recover,decide_eq_true_eq]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def site{n:ℕ}(hn:0<n)(e:Fin n→V)(i:ℕ):V:=e ⟨i%n,Nat.mod_lt _ hn⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem fwd{n:ℕ}(hn:0<n)(i:ℕ):Step n (i%n) ((i+1)%n):=by
 have l:=Nat.mod_lt i hn
 by_cases a:i%n+1<n
 · left;rw[←Nat.mod_add_mod i n 1,Nat.mod_eq_of_lt a]
 · right;have eq:i%n+1=n:=by omega
   exact ⟨eq,by rw[←Nat.mod_add_mod i n 1,eq,Nat.mod_self]⟩ 
omit [DecidableRel G.Adj] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem siteAdj{n:ℕ}(hn:0<n)(e:Fin n→V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)(i:ℕ):
 G.Adj (site hn e i) (site hn e (i+1)):=by
 apply (ed _ _).mpr;exact Or.inl (fwd hn i)
omit [DecidableRel G.Adj] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def line(f:ℕ→V)(ed:∀i,G.Adj (f i) (f (i+1)))(s:ℕ) : (k : ℕ) → G.Walk (f s) (f (s+k))
 | 0 => Walk.nil
 | k+1 =>(line f ed s k).concat (ed _)
omit [DecidableRel G.Adj] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem len(f:ℕ→V)(ed:∀i,G.Adj (f i) (f (i+1)))(s k:ℕ):(line G f ed s k).length=k:=by
 induction k with
 |zero=>rfl
 |succ k ih=>rw[line,SimpleGraph.Walk.length_concat,ih]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem siteBit{n:ℕ}(hn:0<n)(e:Fin n→V)(u:V)(i:ℕ):
 (number G e u).testBit (i%n)=true ↔ G.Adj (site hn e i) u:=bit G e u ⟨_,Nat.mod_lt _ hn⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem guardOne{n:ℕ}(hn:0<n)(e:Fin n→V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)
 (minimal:∀k,OddLength G k→n≤k)(u:V):Guard n 2 (number G e u) (number G e u):=by
 intro a k lt ho ac bc
 have qa:=((siteBit G hn e u a.val).mp (by rwa[Nat.mod_eq_of_lt a.isLt]))
 have qb:=(siteBit G hn e u (a.val+k.val)).mp bc
 let w:=((line G (site hn e) (siteAdj G hn e ed) a.val k.val).concat qb).concat qa.symm
 have ln:w.length=k.val+2:=by simp[w,len]
 exact (Nat.not_le_of_lt lt) (minimal _ ⟨ho,_,w,ln⟩)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem guardTwo{n:ℕ}(hn:0<n)(e:Fin n→V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)
 (minimal:∀k,OddLength G k→n≤k)(u v:V)(uv:G.Adj u v):Guard n 3 (number G e u) (number G e v):=by
 intro a k lt ho ac bc
 have qa:=((siteBit G hn e u a.val).mp (by rwa[Nat.mod_eq_of_lt a.isLt]))
 have qb:=(siteBit G hn e v (a.val+k.val)).mp bc
 let w:=(((line G (site hn e) (siteAdj G hn e ed) a.val k.val).concat qb).concat uv.symm).concat qa.symm
 have ln:w.length=k.val+3:=by simp[w,len]
 exact (Nat.not_le_of_lt lt) (minimal _ ⟨ho,_,w,ln⟩)
end ErdosOddContacts
end

/- Module ErdosContactClasses -/
section
/- An actual spectral cap saturated on an invertible induced submatrix makes empty
contacts isolated and equal contacts false twins, on a triangle-free graph of ANY order.
The resulting induced graph of one representative per contact is an exact retract. -/
namespace ErdosSparseInertia
open Finset Matrix SimpleGraph ErdosOddContacts
variable {a b d:Type*}[Fintype a][DecidableEq a][Fintype b][DecidableEq b]
omit [Fintype a] [DecidableEq a] [DecidableEq b] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem zeroRowMul(M:Matrix a b ℝ)(N:Matrix b d ℝ)(u:a)(zero:∀j,M u j=0):∀q,(M*N) u q=0:=by
 intro q;simp [Matrix.mul_apply,zero]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pointEval(K:Matrix a a ℝ)(u v:a):SchurTwins.form K (SchurTwins.point u) (SchurTwins.point v)=K u v:=by
 unfold SchurTwins.form SchurTwins.point;simp [ite_mul,mul_ite]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem spectralEmpty{k:ℕ}(A:Matrix a a ℝ)(h:A.IsHermitian)(T:Matrix a b ℝ)
 (K:Matrix b b ℝ)(ks:Kᵀ=K)(inv:(Tᵀ*A*T)*K=1)(W:Matrix b (Fin k) ℝ)
 (neg:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Wᵀ*(Tᵀ*A*T)*W) *ᵥ x<0)
 (cap:{i|h.eigenvalues i<0}.ncard≤k)(u:a)(zero:∀j,(A*T) u j=0)(zu:A u u=0):∀w,A u w=0:=by
 let Q:=A*T*K*Tᵀ*A
 have qr:∀w,Q u w=0:=zeroRowMul _ _ _ (zeroRowMul _ _ _ (zeroRowMul _ _ _ zero))
 have atp:Aᵀ=A:=by rw[←Matrix.conjTranspose_eq_transpose_of_trivial,h.eq]
 have qtp:Qᵀ=Q:=by dsimp[Q];simp only[Matrix.transpose_mul,Matrix.transpose_transpose,ks,atp,Matrix.mul_assoc]
 have st:(A-Q)ᵀ=A-Q:=by rw[Matrix.transpose_sub,atp,qtp]
 have sy(i j:a):(A-Q) i j=(A-Q) j i:=congrFun (congrFun st j) i
 have pos(x:a→ℝ):0≤SchurTwins.form (A-Q) x x:=by rw[dotted];exact schurPSD A h T K inv W neg cap x
 have z0:(A-Q) u u=0:=by change A u u-Q u u=0;rw[zu,qr,sub_zero]
 have hn:=(pointEval (A-Q) u u).trans z0
 intro w
 have z:=SchurTwins.null_orthogonal (A-Q) sy pos (SchurTwins.point u) (SchurTwins.point w) hn
 have z2:=(pointEval (A-Q) u w).symm.trans z
 change A u w-Q u w=0 at z2;rwa[qr,sub_zero]at z2
variable {n k:ℕ} (G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→a)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def baseMatrix:Matrix (Fin n) (Fin n) ℝ:=(columns e)ᵀ*(G.adjMatrix ℝ)*columns e
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Saturated (k:ℕ):Prop where
 witness:∃(K:Matrix (Fin n) (Fin n) ℝ)(W:Matrix (Fin n) (Fin k) ℝ), Kᵀ=K ∧ baseMatrix G e*K=1 ∧
  ∀x:Fin k→ℝ,x≠0 → x ⬝ᵥ (Wᵀ*baseMatrix G e*W) *ᵥ x<0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem graphEmptyContact(st:Saturated G e k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤k)
 (u:a)(empty:∀i,¬G.Adj u (e i)):∀w,¬G.Adj u w:=by
 obtain ⟨K,W,ks,inv,neg⟩:=st.witness
 have no(j:Fin n):((G.adjMatrix ℝ)*columns e) u j=0:=by
  simp only[Matrix.mul_apply,columns,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,adjMatrix_apply,if_neg (empty j)]
 have z:=spectralEmpty (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) (columns e) K ks inv W neg cap u no (by simp)
 intro w edge;have h:=z w;simp [SimpleGraph.adjMatrix_apply,edge]at h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem contactFibres(st:Saturated G e k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤k)(tri:G.CliqueFree 3)
 (u v:a)(same:number G e u=number G e v):∀w,G.Adj u w ↔ G.Adj v w:=by
 classical
 have ct(i):G.Adj u (e i) ↔ G.Adj v (e i):=by
  rw[G.adj_comm u,G.adj_comm v,←bit G e u i,←bit G e v i,same]
 by_cases hit:∃i,G.Adj u (e i)
 · obtain ⟨i,ui⟩:=hit
   have uv:¬G.Adj u v:=fun edge=>tri {u,v,e i} (SimpleGraph.is3Clique_triple_iff.mpr ⟨edge,ui,(ct i).mp ui⟩)
   obtain ⟨K,W,ks,inv,neg⟩:=st.witness
   exact graphContactTwins G e K ks inv W neg cap u v ct uv
 · have nu:∀i,¬G.Adj u (e i):=fun i h=>hit ⟨i,h⟩
   have nv:∀i,¬G.Adj v (e i):=fun i h=>nu i ((ct i).mpr h)
   intro w;exact iff_of_false (graphEmptyContact G e st cap u nu w) (graphEmptyContact G e st cap v nv w)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem contactRetract(st:Saturated G e k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤k)(tri:G.CliqueFree 3):
 ∃r:Set.range (number G e)→a,(∀p,number G e (r p)=p.val) ∧
 ∀u v,G.Adj u v ↔ G.Adj (r ⟨number G e u,Set.mem_range_self u⟩) (r ⟨number G e v,Set.mem_range_self v⟩):=by
 classical
 let r(p:Set.range (number G e)):=Classical.choose p.property
 have hr(p:Set.range (number G e)):number G e (r p)=p.val:=Classical.choose_spec p.property
 refine ⟨r,hr,?_⟩
 intro u v
 let pp(w:a):Set.range (number G e):=⟨_,Set.mem_range_self w⟩
 have eh(w):∀z,G.Adj (r (pp w)) z ↔ G.Adj w z:=contactFibres G e st cap tri _ _ (hr (pp w))
 exact (eh u v).symm.trans ((G.adj_comm _ _).trans ((eh v _).symm.trans (G.adj_comm _ _)))
end ErdosSparseInertia
end

/- Module ErdosPentagonSeed -/
section
/- In the homomorphism-cover proof there is no need to distinguish induced complete
blow-ups from their subgraphs. A connected triangle-free graph containing a pentagon
either maps to C5 or contains an induced pentagon with a pendant sixth vertex.
The potential two-step attachment is already a pendant after substituting its middle
vertex into the pentagon. This eliminates the other two initial matrix seeds. -/
namespace ErdosPentagonSeed
open SimpleGraph ErdosOddContacts ErdosShortestOdd
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev F:=Fin 5
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Indep(c:ℕ):Prop:=∀i j:F,c.testBit i.val=true→c.testBit j.val=true→¬CycleAdj 5 i.val j.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Single(c:ℕ):Prop:=∃t:F,∀j:F,c.testBit j.val=true ↔ j=t
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Double(c:ℕ)(t:F):Prop:=∀j:F,c.testBit j.val=true ↔ CycleAdj 5 t.val j.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ctype(c:ℕ):F:=if c=18 then 0 else if c=5 then 1 else if c=10 then 2 else if c=20 then 3 else 4
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(c:ℕ):Decidable (Indep c):=by unfold Indep;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(c:ℕ):Decidable (Single c):=by unfold Single;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(c:ℕ)(t:F):Decidable (Double c t):=by unfold Double;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem types:∀c:Fin 32,Indep c.val→c.val=0 ∨ Single c.val ∨ Double c.val (ctype c.val):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cross:∀b d:F,(∀j:F,CycleAdj 5 b.val j.val→¬CycleAdj 5 d.val j.val)→CycleAdj 5 b.val d.val:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Seed{V:Type*}(G:SimpleGraph V):Prop:=∃(e:F→V)(u:V)(t:F),
 (∀i j,G.Adj (e i) (e j) ↔ CycleAdj 5 i.val j.val) ∧ (∀i,G.Adj (e i) u ↔ i=t)
variable {V:Type*}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem baseInduced {G:SimpleGraph V}(e:F→V)(ec:∀i j,G.Adj (e i) (e j) ↔ CycleAdj 5 i.val j.val):Function.Injective e:=by
 intro i j ij
 have eq:∀k:F,CycleAdj 5 i.val k.val ↔ CycleAdj 5 j.val k.val:=by
  intro k;rw[←ec,←ec,ij]
 exact (show ∀i j:F,(∀k:F,CycleAdj 5 i.val k.val ↔ CycleAdj 5 j.val k.val)→i=j by decide +kernel) i j eq
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem seedOrCycle (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(conn:G.Preconnected)
 (e:F→V)(ec:∀i j,G.Adj (e i) (e j) ↔ CycleAdj 5 i.val j.val):
 Seed G ∨ ∃f:V→F,∀u v,G.Adj u v→CycleAdj 5 (f u).val (f v).val:=by
 classical
 by_cases yes:Seed G
 · exact Or.inl yes
 let m:=number G e
 have comp(u:V):Indep (m u):=by
  intro i j a b edge
  exact tri {e i,e j,u} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(ec i j).mpr edge,(bit G e u i).mp a,(bit G e u j).mp b⟩)
 have double(u:V)(nz:m u≠0):Double (m u) (ctype (m u)):=by
  rcases types ⟨m u,bound _⟩ (comp u) with zero|single|double
  · exact (nz zero).elim
  · obtain ⟨t,st⟩:=single
    exact (yes ⟨e,u,t,ec,fun i=>(bit G e u i).symm.trans (st i)⟩).elim
  · exact double
 have nohit(v:V)(z:m v=0)(i:F):¬G.Adj (e i) v:=by
  intro a;have ca:=(bit G e v i).mpr a
  change (m v).testBit i.val=true at ca;rw[z]at ca;simp at ca
 have step(u v:V)(uv:G.Adj u v)(nz:m u≠0):m v≠0:=by
  intro zv
  let t:=ctype (m u)
  have old(i:F):G.Adj (e i) u ↔ CycleAdj 5 t.val i.val:=(bit G e u i).symm.trans (double u nz i)
  let a:=fun i:F=>if i=t then u else e i
  apply yes;refine ⟨a,v,t,?_,?_⟩
  · intro i j;by_cases it:i=t <;> by_cases jt:j=t
    · subst i;subst j;have empty:∀j:F,¬CycleAdj 5 j.val j.val:=by decide +kernel
      simp [a,empty t]
    · subst i;simp only[a,if_pos rfl,if_neg jt];exact (G.adj_comm _ _).trans (old j)
    · subst j;simp only[a,if_pos rfl,if_neg it];exact (old i).trans (by unfold CycleAdj;exact or_comm)
    · simpa only[a,if_neg it,if_neg jt] using ec i j
  · intro i;by_cases x:i=t
    · subst i;simp only[a,if_pos rfl,iff_true];exact uv
    · simp [a,x,nohit v zv i]
 have walk{u v:V}(p:G.Walk u v):m u≠0→m v≠0:=by
  induction p with
  | nil=>exact id
  | cons ed p ih=>exact fun h=>ih (step _ _ ed h)
 have base:m (e 0)≠0:=fun z=>nohit _ z 1 ((ec 1 0).mpr (by decide +kernel))
 have all(v):m v≠0:=by obtain ⟨p⟩:=conn (e 0) v;exact walk p base
 refine Or.inr ⟨fun u=>ctype (m u),fun u v uv=>cross _ _ (fun j a b=>?_)⟩
 have pu:=(bit G e u j).mp ((double u (all u) j).mpr a)
 have pv:=(bit G e v j).mp ((double v (all v) j).mpr b)
 exact tri {e j,u,v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨pu,pv,uv⟩)
end ErdosPentagonSeed
end

/- Module ErdosFiniteObstruction -/
section
/- Raw witnesses for an integer graph obstruction. Pure finite checks have no
dependency on real eigenvalues or the spectral theorem. -/
namespace ErdosFiniteObstruction
open Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cell (a:Array ℕ)(i j:ℕ):Bool:=(a[i]?.getD 0).testBit j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def mat(n:ℕ)(a:Array ℕ):Matrix (Fin n) (Fin n) ℤ:=fun i j=>if cell a i.val j.val then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ar(n m:ℕ)(a:Array (Array ℤ)):Matrix (Fin n) (Fin m) ℤ:=fun i j=>((a[i.val]?.getD #[])[j.val]?.getD 0)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def vals(n:ℕ)(a:Array ℤ)(i:Fin n):ℤ:=a[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Gram (n:ℕ)(a:Array ℕ):Prop:=∃W:Matrix (Fin n) (Fin 5) ℤ, ∃d:Fin 5→ℤ,
 (∀j,0<d j) ∧ Wᵀ*mat n a*W=diagonal (fun j=> -d j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def InvertibleMask(a:Array ℕ):Prop:=∃D:Matrix (Fin 5) (Fin 5) ℤ,∃d:ℤ,0<d ∧ mat 5 a*D=d • (1:Matrix (Fin 5) (Fin 5) ℤ)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Border(n:ℕ)(a:Array ℕ):Prop:=∃(e f:Fin 5→Fin n)(b:Array ℕ), InvertibleMask b ∧
 (∀i j,cell a (e i).val (e j).val=false) ∧ (∀i j,cell a (f i).val (e j).val=cell b i.val j.val)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Bad(n:ℕ)(a:Array ℕ):Prop:=Border n a ∨ Gram n a
end ErdosFiniteObstruction
end

/- Module ErdosCanonicalSeed -/
section
/- Express the one pendant-pentagon seed as an actual induced six-site graph. -/
namespace ErdosPentagonSeed
open ErdosShortestOdd ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pattern:Array ℕ:=#[50,5,10,20,9,1]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private def j(i:Fin 6):Fin 5:=⟨i.val%5,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem aa:∀t:F,∀i l:Fin 6,i.val<5→l.val<5→
 (CycleAdj 5 (t+j i).val (t+j l).val ↔ cell pattern i.val l.val=true):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem au:∀t:F,∀i l:Fin 6,i.val<5→¬l.val<5→
 (t+j i=t ↔ cell pattern i.val l.val=true):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem ua:∀t:F,∀i l:Fin 6,¬i.val<5→l.val<5→
 (t+j l=t ↔ cell pattern i.val l.val=true):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem uu:∀i l:Fin 6,¬i.val<5→¬l.val<5→cell pattern i.val l.val=false:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
private theorem distinctRows:∀i l:Fin 6,(∀b:Fin 6,cell pattern i.val b.val=cell pattern l.val b.val)→i=l:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem canonical{V:Type*}(G:SimpleGraph V)(seed:Seed G):
 ∃v:Fin 6↪V,∀i l,G.Adj (v i) (v l) ↔ cell pattern i.val l.val=true:=by
 obtain ⟨e,u,t,ed,pend⟩:=seed
 let v(i:Fin 6):V:=if i.val<5 then e (t+j i) else u
 have actual(i l:Fin 6):G.Adj (v i) (v l) ↔ cell pattern i.val l.val=true:=by
  by_cases hi:i.val<5 <;> by_cases hl:l.val<5
  · simpa only[v,if_pos hi,if_pos hl] using (ed _ _).trans (aa t i l hi hl)
  · simpa only[v,if_pos hi,if_neg hl] using (pend _).trans (au t i l hi hl)
  · simpa only[v,if_neg hi,if_pos hl] using (G.adj_comm u _).trans ((pend _).trans (ua t i l hi hl))
  · simp [v,hi,hl,uu i l hi hl]
 have inj:Function.Injective v:=by
  intro i l eq
  apply distinctRows;intro b
  have he:(cell pattern i.val b.val=true ↔ cell pattern l.val b.val=true):=(actual i b).symm.trans (eq ▸ (actual l b))
  exact Bool.eq_iff_iff.mpr he
 exact ⟨⟨v,inj⟩,actual⟩
end ErdosPentagonSeed
end

/- Module ErdosSeedContact -/
section
/- Place labelled vertices beside the actual six-site apple. A repeated vertex is
permitted: any certificate of a nonsingular principal matrix will force it distinct. -/
namespace ErdosSeedContact
open ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev P:=Fin 6
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def fits{V:Type*}(G:SimpleGraph V){n:ℕ}(e:Fin n→ V)(A:Fin n→ Fin n→ Bool):Prop:=
 ∀i j,G.Adj (e i) (e j) ↔ A i j=true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Occurs{V:Type*}(G:SimpleGraph V){n:ℕ}(A:Fin n→ Fin n→ Bool):Prop:=∃e:Fin n→ V,fits G e A
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def raw(n:ℕ)(a:Array ℕ)(i j:Fin n):Bool:=cell a i.val j.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def contactInd(m:ℕ):Prop:=∀i j:P,m.testBit i.val=true→ m.testBit j.val=true→ raw 6 pattern i j=false
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(m:ℕ):Decidable (contactInd m):=by unfold contactInd;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def source{t:ℕ}(cs:Fin t→ℕ)(es:Fin t→ Fin t→ Bool)(i j:Fin (6+t)):Bool:=
 if hi:i.val<6 then
   if hj:j.val<6 then raw 6 pattern ⟨i.val,hi⟩ ⟨j.val,hj⟩
   else (cs ⟨j.val-6,by omega⟩).testBit i.val
 else if hj:j.val<6 then (cs ⟨i.val-6,by omega⟩).testBit j.val else es ⟨i.val-6,by omega⟩ ⟨j.val-6,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pick{V:Type*}{t:ℕ}(e:P→ V)(r:Fin t→ V)(i:Fin (6+t)):V:=
 if h:i.val<6 then e ⟨i.val,h⟩ else r ⟨i.val-6,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem extend{V:Type*}(G:SimpleGraph V){t:ℕ}(e:P→ V)(be:fits G e (raw 6 pattern))(r:Fin t→ V)
 (cs:Fin t→ℕ)(es:Fin t→ Fin t→ Bool)
 (ce:∀i l,G.Adj (e i) (r l) ↔ (cs l).testBit i.val=true)
 (ee:fits G r es):fits G (pick e r) (source cs es):=by
 intro i j
 by_cases hi:i.val<6 <;> by_cases hj:j.val<6
 · simpa only[pick,source,dif_pos hi,dif_pos hj] using be ⟨i.val,hi⟩ ⟨j.val,hj⟩
 · simpa only[pick,source,dif_pos hi,dif_neg hj] using ce ⟨i.val,hi⟩ ⟨j.val-6,by omega⟩
 · simpa only[pick,source,dif_neg hi,dif_pos hj] using (G.adj_comm _ _).trans (ce ⟨j.val,hj⟩ ⟨i.val-6,by omega⟩)
 · simpa only[pick,source,dif_neg hi,dif_neg hj] using ee ⟨i.val-6,by omega⟩ ⟨j.val-6,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pull{V:Type*}(G:SimpleGraph V){n m:ℕ}{H:Fin n→ Fin n→ Bool}{B:Fin m→ Fin m→ Bool}
 {e:Fin n→ V}(be:fits G e H)(p:Fin m→ Fin n)(eq:∀i j,H (p i) (p j)=B i j):Occurs G B:=
 ⟨fun i=>e (p i),fun i j=>(be _ _).trans (by rw[eq])⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem independent{V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (e:P→ V)(be:fits G e (raw 6 pattern))(v:V):contactInd (number G e v):=by
 classical
 intro i j ai aj
 cases h:raw 6 pattern i j with
 | false=>rfl
 | true=>exact False.elim (tri {e i,e j,v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(be i j).mpr h,(bit G e v i).mp ai,(bit G e v j).mp aj⟩))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pairCS(a b:ℕ)(i:Fin 2):ℕ:=if i=0 then a else b
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pairEd(k:Bool)(i j:Fin 2):Bool:=if i=j then false else k
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem actualPair{V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj](e:P→ V)(be:fits G e (raw 6 pattern))(u v:V):
 Occurs G (source (pairCS (number G e u) (number G e v)) (pairEd (decide (G.Adj u v)))):=by
 let r(i:Fin 2):V:=if i=0 then u else v
 refine ⟨pick e r,extend G e be r _ _ ?_ ?_⟩
 · intro i l;by_cases z:l=0
   · simpa only[r,pairCS,if_pos z] using (bit G e u i).symm
   · simpa only[r,pairCS,if_neg z] using (bit G e v i).symm
 · intro i j;fin_cases i <;> fin_cases j <;> simp [r,pairEd,G.adj_comm v u]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def tripleCS(a b:ℕ)(i:Fin 3):ℕ:=if i=2 then b else a
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def tripleEd(i j:Fin 3):Bool:=decide ((i=0 ∧ j=2) ∨ (i=2 ∧ j=0))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem actualTriple{V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj](e:P→ V)(be:fits G e (raw 6 pattern))(u v w:V)
 (same:number G e v=number G e u)(uv:¬G.Adj u v)(uw:G.Adj u w)(vw:¬G.Adj v w):
 Occurs G (source (tripleCS (number G e u) (number G e w)) tripleEd):=by
 let r(i:Fin 3):V:=if i=0 then u else if i=1 then v else w
 refine ⟨pick e r,extend G e be r _ _ ?_ ?_⟩
 · intro i l;fin_cases l
   · simpa [r,tripleCS] using (bit G e u i).symm
   · have h:=(bit G e v i).symm;rw[same]at h;simpa [r,tripleCS] using h
   · simpa [r,tripleCS] using (bit G e w i).symm
 · have vu:¬G.Adj v u:=fun h=>uv h.symm
   have wv:¬G.Adj w v:=fun h=>vw h.symm
   have wu:=uw.symm
   intro i j;fin_cases i <;> fin_cases j <;> simp [r,tripleEd,uv,vu,uw,vw,wv,wu]
end ErdosSeedContact
end

/- Module ErdosSaturatedGram29 -/
section
/- An integer certificate of invertibility and four negative directions transfers
from a labelled finite base to the precise real spectral hypotheses of Schur elimination.
A second principal minor may be taken on any two sites, even the same site. -/
namespace ErdosSaturatedGram29
open Finset Matrix SimpleGraph ErdosSparseInertia ErdosSeedContact ErdosFiniteObstruction
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Cert(n q:ℕ)(a:Array ℕ) where
 D : Matrix (Fin n) (Fin n) ℤ
 den : ℤ
 pd : 0<den
 symm : Dᵀ=D
 inv : mat n a*D=den • (1:Matrix (Fin n) (Fin n) ℤ)
 W : Matrix (Fin n) (Fin q) ℤ
 d : Fin q→ℤ
 positive : ∀j,0<d j
 gram : Wᵀ*mat n a*W=diagonal (fun j=> -d j)
variable {n q:ℕ}{a:Array ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
noncomputable def kinv(t:Cert n q a):Matrix (Fin n) (Fin n) ℝ:=(t.den:ℝ)⁻¹ • realMat t.D
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem inverse(t:Cert n q a):(kinv t)ᵀ=kinv t ∧ realMat (mat n a)*kinv t=1:=by
 have pd:0<(t.den:ℝ):=by exact_mod_cast t.pd
 have dsc:realMat (t.den • (1:Matrix (Fin n) (Fin n) ℤ))=(t.den:ℝ) • (1:Matrix (Fin n) (Fin n) ℝ):=by
  ext i j;by_cases eq:i=j <;> simp [realMat,eq]
 have ce:=congrArg realMat t.inv
 rw[realMul,dsc]at ce
 constructor
 · have dt:(realMat t.D)ᵀ=realMat t.D:=congrArg realMat t.symm
   rw[kinv,Matrix.transpose_smul,dt]
 · rw[kinv,Matrix.mul_smul,ce,smul_smul,inv_mul_cancel₀ pd.ne',one_smul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem negative(t:Cert n q a)(x:Fin q→ℝ)(nz:x≠0):
 x ⬝ᵥ ((realMat t.W)ᵀ*realMat (mat n a)*realMat t.W) *ᵥ x<0:=by
 have cmp:=congrArg realMat t.gram
 rw[realMul,realMul]at cmp
 have hr:(realMat t.W)ᵀ*realMat (mat n a)*realMat t.W=diagonal (fun i=> -(t.d i:ℝ)):=by
  refine cmp.trans ?_
  ext i j;by_cases eq:i=j <;> simp[realMat,diagonal,eq]
 rw[hr]
 obtain ⟨i,hi⟩:(∃i,x i≠0):=by by_contra! h;exact nz (funext h)
 have p(j):0<(t.d j:ℝ):=by exact_mod_cast t.positive j
 have gt:0<∑j,(t.d j:ℝ)*x j^2:=sum_pos' (fun j _=>mul_nonneg (p j).le (sq_nonneg _)) ⟨i,mem_univ _,mul_pos (p i) (sq_pos_of_ne_zero hi)⟩
 have id:x ⬝ᵥ (diagonal (fun i=> -(t.d i:ℝ))) *ᵥ x= -(∑j,(t.d j:ℝ)*x j^2):=by
  unfold dotProduct;rw[←sum_neg_distrib];apply sum_congr rfl;intro j _;rw[mulVec_diagonal];ring
 rw[id];exact neg_neg_of_pos gt
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem principalEq(e:Fin n→ V)(be:fits G e (raw n a)):
 baseMatrix G e=realMat (mat n a):=by
 unfold baseMatrix;rw[principal];ext i j;simp only[submatrix_apply,adjMatrix_apply,be i j,raw,realMat,mat]
 by_cases z:cell a i.val j.val=true <;> simp[z]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem saturated(t:Cert n q a)(e:Fin n→ V)(be:fits G e (raw n a)):Saturated G e q:=by
 refine ⟨kinv t,realMat t.W,(inverse t).1,?_,?_⟩
 · rw[principalEq G e be];exact (inverse t).2
 · rw[principalEq G e be];exact negative t
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem remainderPS(t:Cert n q a)(e:Fin n→ V)(be:fits G e (raw n a))
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤q):
 let A:=G.adjMatrix ℝ
 let T:=columns e
 (A-A*T*kinv t*Tᵀ*A).PosSemidef:=by
 let A:=G.adjMatrix ℝ
 let T:=columns e
 let Q:=A*T*kinv t*Tᵀ*A
 have atp:Aᵀ=A:=by rw[←conjTranspose_eq_transpose_of_trivial,(G.isHermitian_adjMatrix ℝ).eq]
 have qt:Qᵀ=Q:=by dsimp only[Q];simp only[Matrix.transpose_mul,Matrix.transpose_transpose,(inverse t).1,atp,Matrix.mul_assoc]
 apply posSemidef_iff_dotProduct_mulVec.mpr
 constructor
 · change (A-Q)ᴴ=A-Q;rw[conjTranspose_eq_transpose_of_trivial,Matrix.transpose_sub,atp,qt]
 · intro x
   have beq:Tᵀ*A*T=realMat (mat n a):=principalEq G e be
   have iv:(Tᵀ*A*T)*kinv t=1:=by rw[beq];exact (inverse t).2
   have ng:∀z:Fin q→ℝ,z≠0 → z ⬝ᵥ ((realMat t.W)ᵀ*(Tᵀ*A*T)*realMat t.W) *ᵥ z<0:=by rw[beq];exact negative t
   simpa only[star_trivial] using schurPSD A (G.isHermitian_adjMatrix ℝ) T (kinv t) iv (realMat t.W) ng cap x
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem minor2{b:Type*}[Fintype b](R:Matrix b b ℝ)(ps:R.PosSemidef)(u v:b):
 (R u v)^2≤R u u*R v v:=by
 let f:Fin 2→b:=![u,v]
 have h:=((ps.submatrix f).det_nonneg)
 rw[Matrix.det_fin_two]at h
 have sy:R v u=R u v:=by
  have sm:Rᵀ=R:=by rw[←conjTranspose_eq_transpose_of_trivial,ps.isHermitian.eq]
  exact congrFun (congrFun sm u) v
 change 0≤R u u*R v v-R u v*R v u at h
 rw[sy]at h;linarith only[h,show R u v ^ 2=R u v*R u v by ring]
end ErdosSaturatedGram29

/- Compute every one- and two-contact Schur constraint, with integer arithmetic.
The contact sets, not just vertices outside the base, may have repeated labels. -/
namespace ErdosSaturatedGram29
open Finset Matrix SimpleGraph ErdosSparseInertia ErdosSeedContact ErdosFiniteObstruction ErdosOddContacts
variable {n q:ℕ}{a:Array ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bz(m:ℕ)(i:Fin n):ℤ:=if m.testBit i.val then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bil(D:Matrix (Fin n) (Fin n) ℤ)(q r:ℕ):ℤ:=
 ∑j,(∑i,bz q i*D i j)*bz r j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def value(t:Cert n q a)(q r:ℕ)(b:Bool):ℤ:=(if b then t.den else 0)-bil t.D q r
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def diag(t:Cert n q a)(q:ℕ):ℤ:= -bil t.D q q
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem columnValue(e:Fin n→ V)(u:V)(i:Fin n):
 ((G.adjMatrix ℝ)*columns e) u i=(bz (number G e u) i:ℝ):=by
 simp only[mul_apply,columns,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,adjMatrix_apply,bz]
 have bi:=bit G e u i
 by_cases ed:G.Adj u (e i)
 · simp [ed,bi.mpr ed.symm]
 · have no:(number G e u).testBit i.val≠true:=fun h=>ed (bi.mp h).symm
   simp [ed,no]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem projEntry(t:Cert n q a)(e:Fin n→ V)(u v:V):
 let A:=G.adjMatrix ℝ
 let T:=columns e
 (A*T*kinv t*Tᵀ*A) u v=(t.den:ℝ)⁻¹*(bil t.D (number G e u) (number G e v):ℝ):=by
 let A:=G.adjMatrix ℝ
 let T:=columns e
 let X:=A*T
 have atp:Aᵀ=A:=by rw[←conjTranspose_eq_transpose_of_trivial,(G.isHermitian_adjMatrix ℝ).eq]
 have xt:Xᵀ=Tᵀ*A:=by change (A*T)ᵀ=Tᵀ*A;rw[transpose_mul,atp]
 have eq:A*T*kinv t*Tᵀ*A=(t.den:ℝ)⁻¹ • (X*realMat t.D*Xᵀ):=by
  rw[xt,kinv,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]
  simp only[X,Matrix.mul_assoc]
 change (A*T*kinv t*Tᵀ*A) u v=_
 rw[eq];simp only[Matrix.smul_apply,smul_eq_mul]
 congr 1
 have val(p:V)(i:Fin n):X p i=(bz (number G e p) i:ℝ):=columnValue G e p i
 simp only[Matrix.mul_apply,Matrix.transpose_apply,val,realMat,bil,Int.cast_sum,Int.cast_mul]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem scaledEntry(t:Cert n q a)(e:Fin n→ V)(u v:V):
 let A:=G.adjMatrix ℝ
 let T:=columns e
 (t.den:ℝ)*(A-A*T*kinv t*Tᵀ*A) u v=(value t (number G e u) (number G e v) (decide (G.Adj u v)):ℝ):=by
 have hp:0<(t.den:ℝ):=by exact_mod_cast t.pd
 dsimp only[Matrix.sub_apply]
 rw[projEntry]
 simp only[adjMatrix_apply,value,Int.cast_sub]
 by_cases ed:G.Adj u v <;> simp[ed,hp.ne',mul_sub]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairBound(t:Cert n q a)(e:Fin n→ V)(be:fits G e (raw n a))
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤q)(u v:V):
 0≤diag t (number G e u) ∧
 (value t (number G e u) (number G e v) (decide (G.Adj u v)))^2≤diag t (number G e u)*diag t (number G e v):=by
 let A:=G.adjMatrix ℝ
 let T:=columns e
 let R:=A-A*T*kinv t*Tᵀ*A
 have ps:R.PosSemidef:=remainderPS G t e be cap
 have di(w:V):(t.den:ℝ)*R w w=(diag t (number G e w):ℝ):=by
  have ed:decide (G.Adj w w)=false:=decide_eq_false (G.loopless.irrefl w)
  simpa only[ed,value,Bool.false_eq_true,if_false,zero_sub,diag] using scaledEntry G t e w w
 have hp:0≤(t.den:ℝ):=by exact_mod_cast t.pd.le
 have nz:0≤R u u:=ps.diag_nonneg
 constructor
 · have z:=mul_nonneg hp nz;rw[di]at z;exact_mod_cast z
 · have ee:(t.den:ℝ)*R u v=(value t (number G e u) (number G e v) (decide (G.Adj u v)):ℝ):=scaledEntry G t e u v
   have h:=minor2 R ps u v
   have hh:(t.den*R u v)^2≤(t.den*R u u)*(t.den*R v v):=by
    nlinarith only[mul_nonneg (sq_nonneg (t.den:ℝ)) (sub_nonneg.mpr h)]
   rw[ee,di,di] at hh
   exact_mod_cast hh
end ErdosSaturatedGram29
end

/- Module CliqueCover29 -/
section
namespace CliqueCover29
open Finset
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def sites(n:ℕ)(s:ℕ):Finset (Fin n):=univ.filter fun i=>s.testBit i.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def compat(n:ℕ)(A:Array ℕ)(i j:Fin n):Bool:=(A[i.val]?.getD 0).testBit j.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Cliq(n:ℕ)(A:Array ℕ)(S:Finset (Fin n)):Prop:=
 ∀i∈S,∀j∈S,i≠j→compat n A i j=true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n:ℕ)(A:Array ℕ)(S:Finset (Fin n)):Decidable (Cliq n A S):=by unfold Cliq;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Maximal(n:ℕ)(A:Array ℕ)(S:Finset (Fin n)):Prop:=
 Cliq n A S∧∀i:Fin n,∃j∈S,compat n A i j=false

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maximalCover(n:ℕ)(A:Array ℕ)(sy:∀i j,compat n A i j=compat n A j i)
 (no:∀i,compat n A i i=false)(S:Finset (Fin n))(c:Cliq n A S):
 ∃T:Finset (Fin n),S⊆T∧Maximal n A T:=by
 classical
 let cand:=((univ:Finset (Fin n)).powerset).filter (fun T=>S⊆T∧Cliq n A T)
 have ne:cand.Nonempty:=⟨S,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),subset_rfl,c⟩⟩
 obtain ⟨T,ht,largest⟩:=exists_max_image cand Finset.card ne
 obtain ⟨sub,cl⟩:S⊆T∧Cliq n A T:=(mem_filter.mp ht).2
 refine ⟨T,sub,cl,?_⟩
 intro i
 by_cases hi:i∈T
 · exact ⟨i,hi,no i⟩
 by_contra! h
 have ha:∀j∈T,compat n A i j=true:=by
  intro j hj;cases e:compat n A i j
  · exact False.elim (h j hj e)
  · rfl
 have cl2:Cliq n A (insert i T):=by
  intro x hx y hy d
  rcases mem_insert.mp hx with e|e
  · subst x;rcases mem_insert.mp hy with z|z
    · exact False.elim (d z.symm)
    · exact ha y z
  · rcases mem_insert.mp hy with z|z
    · subst y;rw[sy];exact ha x e
    · exact cl x e y z d
 have mem:insert i T∈cand:=mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),sub.trans (subset_insert _ _),cl2⟩
 have gt:=largest _ mem
 rw[card_insert_of_notMem hi]at gt;omega

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Node where
 mask:ℕ
 root:Option ℕ
 pivot:ℕ
 child:Array ℕ
deriving Inhabited

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def nodeValid(n:ℕ)(A roots:Array ℕ)(nodes:Array Node)(k:ℕ)(z:Node):Prop:=
 match z.root with
 | some r=>r<roots.size ∧ sites n z.mask⊆sites n (roots[r]?.getD 0)
 | none=> ∃u:Fin n,u.val=z.pivot ∧ u∈sites n z.mask ∧
   ∀v:Fin n,v∈sites n z.mask→compat n A u v=false→
    let l:=z.child[v.val]?.getD 0
    l<k ∧ ∀i:Fin n,i∈sites n z.mask→(i=v∨compat n A v i=true)→i∈sites n (nodes[l]?.getD default).mask

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n:ℕ)(A roots:Array ℕ)(nodes:Array Node)(k:ℕ)(z:Node):Decidable (nodeValid n A roots nodes k z):=by
 unfold nodeValid;cases z.root <;>infer_instance

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def valid(n:ℕ)(A roots:Array ℕ)(nodes:Array Node)(k:ℕ):Prop:=nodeValid n A roots nodes k (nodes[k]?.getD default)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n:ℕ)(A roots:Array ℕ)(nodes:Array Node)(k:ℕ):Decidable (valid n A roots nodes k):=inferInstanceAs (Decidable (nodeValid n A roots nodes k _))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem coversFrom(n:ℕ)(A roots:Array ℕ)(nodes:Array Node)
 (ok:∀k:Fin nodes.size,valid n A roots nodes k.val)
 (S:Finset (Fin n))(max:Maximal n A S)(k:ℕ)(hk:k<nodes.size)
 (inc:S⊆sites n (nodes[k]?.getD default).mask):
 ∃r:Fin roots.size,S⊆sites n (roots[r.val]?.getD 0):=by
 induction k using Nat.strong_induction_on with
 | h k ih=>
  have h:=ok ⟨k,hk⟩
  let z:=nodes[k]?.getD default
  change nodeValid n A roots nodes k z at h
  cases e:z.root with
  | some r=>
    simp only[nodeValid,e]at h
    exact ⟨⟨r,h.1⟩,inc.trans h.2⟩
  | none=>
    simp only[nodeValid,e]at h
    obtain ⟨u,_,_,uv⟩:=h
    obtain ⟨v,hv,ed⟩:=max.2 u
    obtain ⟨lt,cc⟩:=uv v (inc hv) ed
    refine ih _ lt (lt.trans hk) ?_
    intro i hi
    apply cc i (inc hi)
    by_cases q:i=v
    · exact Or.inl q
    · exact Or.inr (max.1 v hv i hi (Ne.symm q))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem covers(n:ℕ)(A roots:Array ℕ)(nodes:Array Node)
 (sy:∀i j,compat n A i j=compat n A j i)(no:∀i,compat n A i i=false)
 (ok:∀k:Fin nodes.size,valid n A roots nodes k.val)
 (k:ℕ)(hk:k<nodes.size)(full:∀i:Fin n,i∈sites n (nodes[k]?.getD default).mask)
 (S:Finset (Fin n))(cl:Cliq n A S):
 ∃r:Fin roots.size,S⊆sites n (roots[r.val]?.getD 0):=by
 obtain ⟨T,st,max⟩:=maximalCover n A sy no S cl
 obtain ⟨r,h⟩:=coversFrom n A roots nodes ok T max k hk (fun i _=>full i)
 exact ⟨r,st.trans h⟩
end CliqueCover29
end

/- Module OddAnchorBase29 -/
section
namespace OddAnchorBase29
open scoped Matrix
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29
variable {V:Type*}(G:SimpleGraph V)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem shortNo{n g:ℕ}{A:Fin n→Fin n→Bool}(e:Fin n→V)(be:fits G e A)
 (minimal:∀k,OddLength G k → g ≤ k)(s:Fin n)(l:List (Fin n))
 (chain:List.IsChain (fun i j=>A i j=true) (s::l++[s]))
 (od:Odd (l.length+1))(lt:l.length+1<g):False:=by
 let w:=e s::l.map e++[e s]
 have hp:w≠[]:=by simp[w]
 have hc:w.IsChain G.Adj:=by
  simpa only[w,List.map_cons,List.map_append,List.map_nil] using List.isChain_map_of_isChain e (fun i j h=>(be i j).mpr h) chain
 let p:=Walk.ofSupport w hp hc
 have eh:w.head hp=e s:=by simp[w]
 have el:w.getLast hp=e s:=by simp[w]
 have hlen:p.length=l.length+1:=by rw[Walk.length_ofSupport];simp[w]
 exact (Nat.not_le_of_lt lt) (minimal _ ⟨od,_,p.copy eh el,by rw[Walk.length_copy]; exact hlen⟩)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def sourceN{n t:ℕ}(a:Fin n→Fin n→Bool)(cs:Fin t→ℕ)(es:Fin t→Fin t→Bool)(i j:Fin (n+t)):Bool:=
 if hi:i.val<n then
  if hj:j.val<n then a ⟨i.val,hi⟩ ⟨j.val,hj⟩
  else (cs ⟨j.val-n,by omega⟩).testBit i.val
 else if hj:j.val<n then (cs ⟨i.val-n,by omega⟩).testBit j.val else es ⟨i.val-n,by omega⟩ ⟨j.val-n,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def pickN{n t:ℕ}{V:Type*}(e:Fin n→V)(r:Fin t→V)(i:Fin (n+t)):V:=
 if h:i.val<n then e ⟨i.val,h⟩ else r ⟨i.val-n,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem extendN{n t:ℕ}{a:Fin n→Fin n→Bool}(e:Fin n→V)(be:fits G e a)(r:Fin t→V)
 (cs:Fin t→ℕ)(es:Fin t→Fin t→Bool)
 (ce:∀i l,G.Adj (e i) (r l) ↔ (cs l).testBit i.val=true)
 (ee:fits G r es):fits G (pickN e r) (sourceN a cs es):=by
 intro i j
 by_cases hi:i.val<n <;> by_cases hj:j.val<n
 · simpa only[pickN,sourceN,dif_pos hi,dif_pos hj] using be ⟨i.val,hi⟩ ⟨j.val,hj⟩
 · simpa only[pickN,sourceN,dif_pos hi,dif_neg hj] using ce ⟨i.val,hi⟩ ⟨j.val-n,by omega⟩
 · simpa only[pickN,sourceN,dif_neg hi,dif_pos hj] using (G.adj_comm _ _).trans (ce ⟨j.val,hj⟩ ⟨i.val-n,by omega⟩)
 · simpa only[pickN,sourceN,dif_neg hi,dif_neg hj] using ee ⟨i.val-n,by omega⟩ ⟨j.val-n,by omega⟩
variable [DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def oneCS(m:ℕ)(_ : Fin 1):ℕ:=m
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def oneEd(_ _ : Fin 1):Bool:=false
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem actualOne{n:ℕ}{a:Fin n→Fin n→Bool}(e:Fin n→V)(be:fits G e a)(u:V):
 Occurs G (sourceN a (oneCS (number G e u)) oneEd):=by
 let r(_:Fin 1):V:=u
 refine ⟨pickN e r,extendN G e be r _ _ ?_ ?_⟩
 · intro i j;exact (bit G e u i).symm
 · intro i j;exact iff_of_false (G.loopless.irrefl u) Bool.false_ne_true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem actualPair{n:ℕ}{a:Fin n→Fin n→Bool}(e:Fin n→V)(be:fits G e a)(u v:V):
 Occurs G (sourceN a (pairCS (number G e u) (number G e v)) (pairEd (decide (G.Adj u v)))):=by
 let r(i:Fin 2):V:=if i=0 then u else v
 refine ⟨pickN e r,extendN G e be r _ _ ?_ ?_⟩
 · intro i l;by_cases z:l=0
   · simpa only[r,pairCS,if_pos z] using (bit G e u i).symm
   · simpa only[r,pairCS,if_neg z] using (bit G e v i).symm
 · intro i j;fin_cases i <;> fin_cases j <;> simp [r,pairEd,G.adj_comm v u]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ShortCert(n g:ℕ)(A:Fin n→Fin n→Bool)(s:Fin n)(l:List (Fin n)):Prop:=
 List.IsChain (fun i j=>A i j=true) (s::l++[s]) ∧ Odd (l.length+1) ∧ l.length+1<g
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n g:ℕ)(A:Fin n→Fin n→Bool)(s:Fin n)(l:List (Fin n)):Decidable (ShortCert n g A s l):=by unfold ShortCert;infer_instance
omit [DecidableRel G.Adj] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem certNo{n g:ℕ}{A:Fin n→Fin n→Bool}(h:Occurs G A)(minimal:∀k,OddLength G k → g ≤ k)
 {s:Fin n}{l:List (Fin n)}(z:ShortCert n g A s l):False:=by
 obtain ⟨e,be⟩:=h
 exact shortNo G e be minimal s l z.1 z.2.1 z.2.2
variable [Fintype V][DecidableEq V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sameRow{n q:ℕ}{a:Array ℕ}(t:Cert n q a)(e:Fin n→V)(be:fits G e (raw n a))
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤q)
 (u v:V)(eq:number G e u=number G e v):∀w,G.Adj u w↔G.Adj v w:=by
 have pb:=pairBound G t e be cap u v
 have non:¬G.Adj u v:=by
  intro ed
  have b:=pb.2
  rw[←eq,decide_eq_true ed]at b
  simp only[value,if_true] at b
  change (t.den + diag t (number G e u)) ^ 2 ≤ _ at b
  nlinarith only[t.pd,pb.1,b,mul_pos t.pd t.pd,mul_nonneg t.pd.le pb.1]
 let A:=G.adjMatrix ℝ
 let T:=ErdosSparseInertia.columns e
 let P(c d:ℕ):ℝ:=(t.den:ℝ)⁻¹*(bil t.D c d:ℝ)
 let R:=A-A*T*kinv t*Tᵀ*A
 have ps:R.PosSemidef:=remainderPS G t e be cap
 have ent(i j:V):R i j=A i j-P (number G e i) (number G e j):=by
  simp only[R,Matrix.sub_apply,P,A,T]
  rw[projEntry]
 have sy(i j:V):R i j=R j i:=by
  have sm:Rᵀ=R:=by rw[←Matrix.conjTranspose_eq_transpose_of_trivial,ps.isHermitian.eq]
  exact (congrFun (congrFun sm i) j).symm
 have pp:∀x,0≤SchurTwins.form (fun i j=>A i j-P (number G e i) (number G e j)) x x:=by
  intro x
  have h:=Matrix.posSemidef_iff_dotProduct_mulVec.mp ps |>.2 x
  simp only[star_trivial,Matrix.mulVec,dotProduct]at h
  unfold SchurTwins.form
  simp only[←ent,←Finset.mul_sum,mul_assoc]
  exact h
 have zz:=SchurTwins.contact_twins A (number G e) P (fun i j=>by rw[←ent,←ent,sy]) pp u v eq (by simp[A]) (by simp[A,non]) (by simp[A])
 intro w
 have z:=zz w
 change (G.adjMatrix ℝ) u w=(G.adjMatrix ℝ) v w at z
 simp only[SimpleGraph.adjMatrix_apply]at z
 by_cases hu:G.Adj u w <;> by_cases hv:G.Adj v w <;> simp_all
end OddAnchorBase29
end

/- Module OddAnchorLabels29 -/
section
namespace OddAnchorLabels29
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 ErdosFiniteObstruction Finset
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def normalize{n:ℕ}(hn:0<n)(i:ℕ):Fin n:=⟨i%n,Nat.mod_lt _ hn⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def shortAt{n:ℕ}(hn:0<n)(g:ℕ)(A:Fin n→Fin n→Bool)(w:List ℕ):Prop:=
 match w with
 | []=>False
 | s::l=>ShortCert n g A (normalize hn s) (l.map (normalize hn))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n:ℕ}(hn:0<n)(g:ℕ)(A:Fin n→Fin n→Bool)(w:List ℕ):Decidable (shortAt hn g A w):=by
 cases w <;> unfold shortAt <;> infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem shortAtNo{V:Type*}(G:SimpleGraph V){n:ℕ}(hn:0<n){g:ℕ}{A:Fin n→Fin n→Bool}
 (h:Occurs G A)(min:∀k,OddLength G k → g ≤ k)(w:List ℕ)(z:shortAt hn g A w):False:=by
 cases w with
 | nil=>exact z
 | cons s l=>exact certNo G h min z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def labelBits{n m:ℕ}(a M:Array ℕ)(i:Fin (n+m)):ℕ:=
 if i.val<n then a[i.val]?.getD 0 else M[i.val-n]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def external(m:ℕ)(M:Array ℕ)(i:Fin m):ℕ:=M[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def RowOK(n q g m:ℕ){a:Array ℕ}(t:Cert n q a)(M:Array ℕ)(rows:Array (List ℕ))(k:Fin (2^n)):Prop:=
 (∃ i:Fin (n+m),labelBits a M i=k.val) ∨
 shortAt (show 0<n+1 by omega) g (sourceN (raw n a) (oneCS k.val) oneEd) (rows[k.val]?.getD []) ∨
 diag t k.val<0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n q g m:ℕ){a:Array ℕ}(t:Cert n q a)(M:Array ℕ)(rows:Array (List ℕ))(k:Fin (2^n)):Decidable (RowOK n q g m t M rows k):=by unfold RowOK;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def PairOK(n q g m:ℕ){a:Array ℕ}(t:Cert n q a)(M zero one:Array ℕ)
 (bad:Array (List ℕ))(i j:Fin m)(b:Bool):Prop:=
 i=j ∨ (if b then cell one i.val j.val else cell zero i.val j.val)=true ∨
 shortAt (show 0<n+2 by omega) g (sourceN (raw n a) (pairCS (external m M i) (external m M j)) (pairEd b))
   (bad[2*(i.val*m+j.val)+(if b then 1 else 0)]?.getD []) ∨
 diag t (external m M i)*diag t (external m M j)<(value t (external m M i) (external m M j) b)^2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n q g m:ℕ){a:Array ℕ}(t:Cert n q a)(M zero one:Array ℕ)(bad:Array (List ℕ))(i j:Fin m)(b:Bool):Decidable (PairOK n q g m t M zero one bad i j b):=by unfold PairOK;infer_instance
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
variable {n q g m:ℕ}{a:Array ℕ}(t:Cert n q a)(e:Fin n→V)(be:fits G e (raw n a))
variable (minimal:∀k,OddLength G k → g ≤ k)
variable (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤q)
include be minimal cap in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCover(M:Array ℕ)(rows:Array (List ℕ))(ok:∀k:Fin (2^n),RowOK n q g m t M rows k)(u:V):
 ∃i:Fin (n+m),labelBits a M i=number G e u:=by
 let k:Fin (2^n):=⟨number G e u,bound _⟩
 have h:=ok k
 rcases h with h|h|h
 · exact h
 · exact False.elim (shortAtNo G (by omega) (actualOne G e be u) minimal _ h)
 · exact False.elim ((not_lt_of_ge (pairBound G t e be cap u u).1) h)
include be minimal cap in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCover(M zero one:Array ℕ)(bad:Array (List ℕ))
 (ok:∀i j:Fin m,∀b,PairOK n q g m t M zero one bad i j b)
 (i j:Fin m)(ne:i≠j)(u v:V)(hu:number G e u=external m M i)(hv:number G e v=external m M j):
 (if decide (G.Adj u v) then cell one i.val j.val else cell zero i.val j.val)=true:=by
 let b:=decide (G.Adj u v)
 rcases ok i j b with h|h|h|h
 · exact False.elim (ne h)
 · exact h
 · have hh:=OddAnchorBase29.actualPair G e be u v
   rw[hu,hv]at hh
   exact False.elim (shortAtNo G (by omega) hh minimal _ h)
 · have hh:=(pairBound G t e be cap u v).2
   rw[hu,hv]at hh;exact False.elim ((not_lt_of_ge hh) h)

end OddAnchorLabels29
end

/- Module OddMapTree29 -/
section
namespace OddMapTree29
open Finset CliqueCover29 ErdosShortestOdd ErdosFiniteObstruction
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Node(n:ℕ) where
 mask:ℕ
 upper:Array ℕ
 colors:Option (Array ℕ)
 cycle:List (Fin n)
 delV:List (Fin n×ℕ)
 delE:List (Fin n×Fin n×ℕ)
deriving Inhabited
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def edge{n:ℕ}(z:Node n)(i j:Fin n):Bool:=cell z.upper i.val j.val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def shade{n:ℕ}(c:Array ℕ)(i:Fin n):Fin 5:=⟨((getElem? c i.val).getD 0)%5,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def C5OK{n:ℕ}(z:Node n)(c:Array ℕ):Prop:=
 ∀i∈sites n z.mask,∀j∈sites n z.mask,edge z i j=true→CycleAdj 5 (shade c i).val (shade c j).val
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n:ℕ}(z:Node n)(c:Array ℕ):Decidable (C5OK z c):=by unfold C5OK;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def VertexBranch{n:ℕ}(z child:Node n)(v:Fin n):Prop:=
 (∀i:Fin n,i∈sites n z.mask→i≠v→i∈sites n child.mask) ∧
 ∀i j:Fin n,i∈sites n z.mask→j∈sites n z.mask→i≠v→j≠v→edge z i j=true→edge child i j=true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n:ℕ}(z child:Node n)(v:Fin n):Decidable (VertexBranch z child v):=by
 unfold VertexBranch
 apply instDecidableAnd
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def EdgeBranch{n:ℕ}(z child:Node n)(u v:Fin n):Prop:=
 sites n z.mask⊆sites n child.mask ∧
 ∀i∈sites n z.mask,∀j∈sites n z.mask,¬(i=u∧j=v)→¬(i=v∧j=u)→edge z i j=true→edge child i j=true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n:ℕ}(z child:Node n)(u v:Fin n):Decidable (EdgeBranch z child u v):=by unfold EdgeBranch;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def CoveredVertex{n:ℕ}(req:Fin n→Bool)(z:Node n)(i:Fin n):Prop:=
 req i=true ∨ ∃p∈z.delV,p.1=i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n:ℕ}(req:Fin n→Bool)(z:Node n)(i:Fin n):Decidable (CoveredVertex req z i):=by unfold CoveredVertex;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def CoveredEdge{n:ℕ}(fixed:Fin n→Fin n→Bool)(z:Node n)(i j:Fin n):Prop:=
 fixed i j=true ∨ ∃p∈z.delE,(p.1=i∧p.2.1=j)∨(p.1=j∧p.2.1=i)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n:ℕ}(fixed:Fin n→Fin n→Bool)(z:Node n)(i j:Fin n):Decidable (CoveredEdge fixed z i j):=by unfold CoveredEdge;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ShortSplit{n g:ℕ}(req:Fin n→Bool)(fixed:Fin n→Fin n→Bool)(z:Node n):Prop:=
 match z.cycle with
 | []=>False
 | s::l=>Odd (l.length+1)∧l.length+1<g∧
   (∀i∈s::l,CoveredVertex req z i)∧
   List.IsChain (CoveredEdge fixed z) (s::l++[s])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n g:ℕ}(req:Fin n→Bool)(fixed:Fin n→Fin n→Bool)(z:Node n):Decidable (ShortSplit (g:=g) req fixed z):=by
 unfold ShortSplit;split <;> infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Valid{n g:ℕ}(req:Fin n→Bool)(fixed:Fin n→Fin n→Bool)(nodes:Array (Node n))(k:ℕ):Prop:=
 let z:=nodes[k]?.getD default
 match z.colors with
 | some c=>C5OK z c
 | none=>ShortSplit (g:=g) req fixed z∧
   (∀p∈z.delV,p.2<k∧VertexBranch z (nodes[p.2]?.getD default) p.1)∧
   (∀p∈z.delE,p.2.2<k∧EdgeBranch z (nodes[p.2.2]?.getD default) p.1 p.2.1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n g:ℕ}(req:Fin n→Bool)(fixed:Fin n→Fin n→Bool)(nodes:Array (Node n))(k:ℕ):Decidable (Valid (g:=g) req fixed nodes k):=by
 unfold Valid;dsimp only;split <;> infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def NoShort{n:ℕ}(g:ℕ)(T:Finset (Fin n))(E:Fin n→Fin n→Prop):Prop:=
 ∀s:Fin n,∀l:List (Fin n),Odd (l.length+1)→l.length+1<g→
 (∀i∈s::l,i∈T)→List.IsChain E (s::l++[s])→False
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sound{n g:ℕ}(req:Fin n→Bool)(fixed:Fin n→Fin n→Bool)(nodes:Array (Node n))
 (ok:∀k:Fin nodes.size,Valid (g:=g) req fixed nodes k.val)
 (T:Finset (Fin n))(E:Fin n→Fin n→Prop)(sy:∀i j,E i j→E j i)
 (allReq:∀i,req i=true→i∈T)(allFixed:∀i∈T,∀j∈T,fixed i j=true→E i j)
 (no:NoShort g T E)(k:ℕ)(hk:k<nodes.size)
 (inc:T⊆sites n (nodes[k]?.getD default).mask)
 (dom:∀i∈T,∀j∈T,E i j→edge (nodes[k]?.getD default) i j=true):
 ∃f:Fin n→Fin 5,∀i∈T,∀j∈T,E i j→CycleAdj 5 (f i).val (f j).val:=by
 classical
 induction k using Nat.strong_induction_on with
 | h k ih=>
  let z:=nodes[k]?.getD default
  have h:=ok ⟨k,hk⟩
  change (match z.colors with | some c=>C5OK z c | none=>_) at h
  cases ec:z.colors with
  | some c=>
    rw[ec]at h
    exact ⟨shade c,fun i hi j hj ed=>h i (inc hi) j (inc hj) (dom i hi j hj ed)⟩
  | none=>
    rw[ec]at h
    by_cases v:∃p∈z.delV,p.1∉T
    · obtain ⟨p,hp,pn⟩:=v
      obtain ⟨lt,br⟩:=h.2.1 p hp
      refine ih _ lt (lt.trans hk) (fun i hi=>br.1 i (inc hi) (fun q=>pn (q ▸ hi))) ?_
      intro i hi j hj ed
      exact br.2 i j (inc hi) (inc hj) (fun q=>pn (q ▸ hi)) (fun q=>pn (q ▸ hj)) (dom i hi j hj ed)
    · push Not at v
      by_cases ex:∃p∈z.delE,¬E p.1 p.2.1
      · obtain ⟨p,hp,pn⟩:=ex
        obtain ⟨lt,br⟩:=h.2.2 p hp
        refine ih _ lt (lt.trans hk) (inc.trans br.1) ?_
        intro i hi j hj ed
        exact br.2 i (inc hi) j (inc hj) (fun ⟨ei,ej⟩=>pn (ei ▸ ej ▸ ed))
          (fun ⟨ei,ej⟩=>pn (ej ▸ ei ▸ sy i j ed)) (dom i hi j hj ed)
      · push Not at ex
        have ss:ShortSplit (g:=g) req fixed z:=h.1
        cases cc:z.cycle with
        | nil=>simp only[ShortSplit,cc]at ss
        | cons s l=>
          simp only[ShortSplit,cc]at ss
          have pres:∀i∈s::l,i∈T:=by
            intro i hi
            rcases ss.2.2.1 i hi with a|a
            · exact allReq i a
            · obtain ⟨p,hp,e⟩:=a;exact e ▸ v p hp
          have chain:List.IsChain E (s::l++[s]):=by
            apply List.IsChain.imp_of_mem_imp ?_ ss.2.2.2
            intro i j hi hj cov
            have on:∀i∈s::l++[s],i∈T:=by
              intro i hi;rw[List.mem_append]at hi
              rcases hi with hi|hi
              · exact pres i hi
              · simp only[List.mem_singleton]at hi;exact hi ▸ pres s List.mem_cons_self
            rcases cov with c|c
            · exact allFixed i (on i hi) j (on j hj) c
            · obtain ⟨p,hp,ee|ee⟩:=c
              · exact ee.1 ▸ ee.2 ▸ ex p hp
              · exact ee.2 ▸ ee.1 ▸ sy _ _ (ex p hp)
          exact False.elim (no s l ss.1 ss.2.1 pres chain)
end OddMapTree29
end

/- Module OddAnchorClose29 -/
section
namespace OddAnchorClose29
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 ErdosFiniteObstruction Finset
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def front(n m:ℕ)(i:Fin n):Fin (n+m):=⟨i.val,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def back(n m:ℕ)(i:Fin m):Fin (n+m):=⟨n+i.val,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def required(n m:ℕ)(i:Fin (n+m)):Bool:=decide (i.val<n)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def full(n m:ℕ)(a M one:Array ℕ):Fin (n+m)→Fin (n+m)→Bool:=
 sourceN (raw n a) (external m M) (raw m one)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def fixed(n m:ℕ)(a M zero one:Array ℕ):Fin (n+m)→Fin (n+m)→Bool:=
 sourceN (raw n a) (external m M) (fun i j=>cell one i.val j.val && !cell zero i.val j.val)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def RootOK(n m:ℕ)(a M one roots ix:Array ℕ)(trees:Array (OddMapTree29.Node (n+m)))(r:Fin roots.size):Prop:=
 let k:=ix[r.val]?.getD 0
 let z:=trees[k]?.getD default
 k<trees.size ∧
 (∀i:Fin (n+m), (if h:i.val<n then True else ⟨i.val-n,by omega⟩∈CliqueCover29.sites m (roots[r.val]?.getD 0))→i∈CliqueCover29.sites (n+m) z.mask) ∧
 ∀i j:Fin (n+m),full n m a M one i j=true→OddMapTree29.edge z i j=true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n m:ℕ)(a M one roots ix:Array ℕ)(trees:Array (OddMapTree29.Node (n+m)))(r:Fin roots.size):Decidable (RootOK n m a M one roots ix trees r):=by
 unfold RootOK;dsimp only;infer_instance
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem anchorNumber{n:ℕ}{a:Array ℕ}(e:Fin n→V)(be:fits G e (raw n a))
 (boundA:∀i:Fin n,a[i.val]?.getD 0<2^n)(i:Fin n):
 number G e (e i)=a[i.val]?.getD 0:=by
 apply Nat.eq_of_testBit_eq
 intro k
 by_cases hk:k<n
 · have h:=bit G e (e i) ⟨k,hk⟩
   have q:=be i ⟨k,hk⟩
   change (number G e (e i)).testBit k=_
   rw[G.adj_comm]at h
   cases z:(number G e (e i)).testBit k <;> cases w:(a[i.val]?.getD 0).testBit k <;>
      simp_all[raw,cell]
 · have h1:number G e (e i)<2^n:=bound _
   have h2:=boundA i
   have h3:2^n≤2^k:=Nat.pow_le_pow_right (by omega) (by omega)
   rw[Nat.testBit_lt_two_pow (h1.trans_le h3),Nat.testBit_lt_two_pow (h2.trans_le h3)]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem stepFive(i j:Fin 5)(z:CycleAdj 5 i.val j.val):j=i+1∨i=j+1:=by
 have h:∀a b:Fin 5,CycleAdj 5 a.val b.val→b=a+1∨a=b+1:=by decide +kernel
 exact h i j z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem finish{n q g m:ℕ}{a:Array ℕ}(t:Cert n q a)(hn:0<n)(e:Fin n→V)(be:fits G e (raw n a))
 (minimal:∀k,OddLength G k → g ≤ k)
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤q)
 (M zero one both:Array ℕ)(rows bad:Array (List ℕ))
 (boundA:∀i:Fin n,a[i.val]?.getD 0<2^n)
 (distinct:Function.Injective (labelBits (n:=n) (m:=m) a M))
 (rowOK:∀k:Fin (2^n),RowOK n q g m t M rows k)
 (pairOK:∀i j:Fin m,∀b,PairOK n q g m t M zero one bad i j b)
 (comp:∀i j:Fin m, CliqueCover29.compat m both i j=(cell zero i.val j.val || cell one i.val j.val))
 (sy:∀i j,CliqueCover29.compat m both i j=CliqueCover29.compat m both j i)
 (no:∀i,CliqueCover29.compat m both i i=false)
 (roots:Array ℕ)(cn:Array CliqueCover29.Node)
 (cOK:∀k:Fin cn.size,CliqueCover29.valid m both roots cn k.val)
 (ck:ℕ)(ckin:ck<cn.size)(cfull:∀i:Fin m,i∈CliqueCover29.sites m (cn[ck]?.getD default).mask)
 (trees:Array (OddMapTree29.Node (n+m)))(ix:Array ℕ)
 (treeOK:∀k:Fin trees.size,OddMapTree29.Valid (g:=g) (required n m) (fixed n m a M zero one) trees k.val)
 (rootOK:∀r:Fin roots.size,RootOK n m a M one roots ix trees r):
 ∃f:V→Fin 5,∀u v,G.Adj u v → (f v=f u+1∨f u=f v+1):=by
 classical
 let lab(u:V):Fin (n+m):=Classical.choose (rowCover G t e be minimal cap M rows rowOK u)
 have labEq(u:V):labelBits a M (lab u)=number G e u:=Classical.choose_spec (rowCover G t e be minimal cap M rows rowOK u)
 have anc(i:Fin n):lab (e i)=front n m i:=by
  apply distinct
  rw[labEq,anchorNumber G e be boundA]
  simp only[labelBits,front,i.isLt,if_true]
 let T:Finset (Fin (n+m)):=univ.image lab
 have pre(i:Fin (n+m))(hi:i∈T):∃u:V,lab u=i:=by
  obtain ⟨u,_,h⟩:=mem_image.mp hi;exact ⟨u,h⟩
 let rep(i:Fin (n+m)):V:=if h:i∈T then Classical.choose (pre i h) else e ⟨0,hn⟩
 have rlab(i:Fin (n+m))(hi:i∈T):lab (rep i)=i:=by
  simp only[rep,dif_pos hi];exact Classical.choose_spec (pre i hi)
 have rnum(i:Fin (n+m))(hi:i∈T):number G e (rep i)=labelBits a M i:=by
  rw[←labEq,rlab i hi]
 let E(i j:Fin (n+m)):Prop:=G.Adj (rep i) (rep j)
 have labT(u:V):lab u∈T:=mem_image.mpr ⟨u,mem_univ _,rfl⟩
 have rreq(i:Fin (n+m))(hr:required n m i=true):i∈T:=by
  have h:i.val<n:=of_decide_eq_true hr
  let j:Fin n:=⟨i.val,h⟩
  have ef:front n m j=i:=Fin.ext rfl
  rw[←ef,←anc];exact labT _
 have anchorEdge(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(h:i.val<n):
 E i j ↔ (labelBits a M j).testBit i.val=true:=by
  let l:Fin n:=⟨i.val,h⟩
  have rw1:number G e (rep i)=number G e (e l):=by
   rw[rnum i hi,anchorNumber G e be boundA]
   simp only[labelBits,h,if_true,l]
  have z:=sameRow G t e be cap (rep i) (e l) rw1 (rep j)
  exact z.trans ((bit G e (rep j) l).symm.trans (by rw[rnum j hj]))
 have anchorSym(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(h:i.val<n):
 E i j↔full n m a M one i j=true:=by
  rw[anchorEdge i j hi hj h]
  by_cases hjn:j.val<n
  · have eq:raw n a ⟨i.val,h⟩ ⟨j.val,hjn⟩=raw n a ⟨j.val,hjn⟩ ⟨i.val,h⟩:=by
     apply Bool.eq_iff_iff.mpr
     exact (be _ _).symm.trans ((G.adj_comm _ _).trans (be _ _))
    simpa only[full,sourceN,dif_pos h,dif_pos hjn,labelBits,if_pos hjn,raw,cell] using congrArg (·=true) eq.symm |>.to_iff
  · simp only[full,sourceN,dif_pos h,dif_neg hjn,labelBits,if_neg hjn,external]
 have pairPresent(i j:Fin m)(hi:back n m i∈T)(hj:back n m j∈T)(ne:i≠j):
 (if decide (E (back n m i) (back n m j)) then cell one i.val j.val else cell zero i.val j.val)=true:=by
  apply pairCover G t e be minimal cap M zero one bad pairOK i j ne
  · rw[rnum _ hi];simp [labelBits,back,external]
  · rw[rnum _ hj];simp [labelBits,back,external]
 have upper(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(ed:E i j):full n m a M one i j=true:=by
  by_cases h:i.val<n
  · exact (anchorSym i j hi hj h).mp ed
  by_cases h':j.val<n
  · have z:full n m a M one j i=true:=(anchorSym j i hj hi h').mp ed.symm
    simpa only[full,sourceN,dif_neg h,dif_pos h'] using z
  let u:Fin m:=⟨i.val-n,by omega⟩
  let v:Fin m:=⟨j.val-n,by omega⟩
  have ei:back n m u=i:=Fin.ext (by simp[back,u];omega)
  have ej:back n m v=j:=Fin.ext (by simp[back,v];omega)
  have ne:u≠v:=by
   intro eq
   have same:i=j:=ei.symm.trans (eq ▸ ej)
   exact G.loopless.irrefl _ (same ▸ ed)
  have z:=pairPresent u v (ei ▸ hi) (ej ▸ hj) ne
  rw[ei,ej,decide_eq_true ed]at z
  simp only[if_true]at z
  simpa only[full,sourceN,dif_neg h,dif_neg h',raw,u,v] using z
 have must(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(ed:fixed n m a M zero one i j=true):E i j:=by
  by_cases h:i.val<n
  · apply (anchorSym i j hi hj h).mpr
    by_cases h':j.val<n
    · simpa only[fixed,full,sourceN,dif_pos h,dif_pos h'] using ed
    · simpa only[fixed,full,sourceN,dif_pos h,dif_neg h'] using ed
  by_cases h':j.val<n
  · apply Adj.symm;apply (anchorSym j i hj hi h').mpr
    simpa only[fixed,full,sourceN,dif_neg h,dif_pos h'] using ed
  let u:Fin m:=⟨i.val-n,by omega⟩
  let v:Fin m:=⟨j.val-n,by omega⟩
  have ei:back n m u=i:=Fin.ext (by simp[back,u];omega)
  have ej:back n m v=j:=Fin.ext (by simp[back,v];omega)
  have ed':cell one u.val v.val=true∧cell zero u.val v.val=false:=by
   simpa only[fixed,sourceN,dif_neg h,dif_neg h',Bool.and_eq_true,Bool.not_eq_true',u,v] using ed
  have ne:u≠v:=by
   intro eq
   have z:=no u
   rw[comp]at z
   have eo:=ed'.1
   rw[←eq]at eo
   simp[eo]at z
  by_contra ff
  have z:=pairPresent u v (ei ▸ hi) (ej ▸ hj) ne
  rw[ei,ej,decide_eq_false ff]at z
  simp[ed'.2]at z
 let S:Finset (Fin m):=univ.filter fun i=>back n m i∈T
 have sc:CliqueCover29.Cliq m both S:=by
  intro i hi j hj ne
  have p:=pairPresent i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 ne
  rw[comp]
  cases cc:decide (E (back n m i) (back n m j)) <;> simp_all
 obtain ⟨r,rr⟩:=CliqueCover29.covers m both roots cn sy no cOK ck ckin cfull S sc
 let k:=ix[r.val]?.getD 0
 have rk:=rootOK r
 have tk:k<trees.size:=rk.1
 have sub:T⊆CliqueCover29.sites (n+m) (trees[k]?.getD default).mask:=by
  intro i hi
  apply rk.2.1
  by_cases h:i.val<n
  · simp[h]
  · simp only[dif_neg h]
    let j:Fin m:=⟨i.val-n,by omega⟩
    apply rr
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change back n m j∈T
    have eq:back n m j=i:=by apply Fin.ext;simp[back,j];omega
    rw[eq];exact hi
 have dom:∀i∈T,∀j∈T,E i j→OddMapTree29.edge (trees[k]?.getD default) i j=true:=by
  intro i hi j hj ed;exact rk.2.2 i j (upper i j hi hj ed)
 have short:OddMapTree29.NoShort g T E:=by
  intro s l od lt _ chain
  have hc:List.IsChain (fun i j=>decide (E i j)=true) (s::l++[s]):=chain.imp (fun _ _ h=>decide_eq_true h)
  exact shortNo G rep (A:=fun i j=>decide (E i j)) (fun i j=>by simp[E]) minimal s l hc od lt
 obtain ⟨f,hm⟩:=OddMapTree29.sound (required n m) (fixed n m a M zero one) trees treeOK T E (fun _ _ h=>h.symm) rreq (fun i hi j hj=>must i j hi hj) short k tk sub dom
 refine ⟨fun u=>f (lab u),?_⟩
 intro u v ed
 have uu:number G e (rep (lab u))=number G e u:=by rw[rnum _ (labT u),labEq]
 have vv:number G e (rep (lab v))=number G e v:=by rw[rnum _ (labT v),labEq]
 have h:=((sameRow G t e be cap (rep (lab u)) u uu v).mpr ed).symm
 have h':= ((sameRow G t e be cap (rep (lab v)) v vv (rep (lab u))).mpr h).symm
 exact stepFive _ _ (hm _ (labT u) _ (labT v) h')
end OddAnchorClose29
end

/- Module OddAnchorPSD29 -/
section
namespace OddAnchorPSD29
open scoped Matrix
open ErdosSparseInertia SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 ErdosFiniteObstruction Finset Matrix
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
variable {n q:ℕ}{a:Array ℕ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairBoundPSD(t:Cert n q a)(e:Fin n→ V)
 (ps0:((G.adjMatrix ℝ)-(G.adjMatrix ℝ)*ErdosSparseInertia.columns e*kinv t*(ErdosSparseInertia.columns e)ᵀ*(G.adjMatrix ℝ)).PosSemidef)(u v:V):
 0≤ErdosSaturatedGram29.diag t (number G e u) ∧
 (value t (number G e u) (number G e v) (decide (G.Adj u v)))^2≤ErdosSaturatedGram29.diag t (number G e u)*ErdosSaturatedGram29.diag t (number G e v):=by
 let A:=G.adjMatrix ℝ
 let T:=columns e
 let R:=A-A*T*kinv t*Tᵀ*A
 have ps:R.PosSemidef:=ps0
 have di(w:V):(t.den:ℝ)*R w w=(ErdosSaturatedGram29.diag t (number G e w):ℝ):=by
  have ed:decide (G.Adj w w)=false:=decide_eq_false (G.loopless.irrefl w)
  simpa only[ed,value,Bool.false_eq_true,if_false,zero_sub,ErdosSaturatedGram29.diag] using scaledEntry G t e w w
 have hp:0≤(t.den:ℝ):=by exact_mod_cast t.pd.le
 have nz:0≤R u u:=ps.diag_nonneg
 constructor
 · have z:=mul_nonneg hp nz;rw[di]at z;exact_mod_cast z
 · have ee:(t.den:ℝ)*R u v=(value t (number G e u) (number G e v) (decide (G.Adj u v)):ℝ):=scaledEntry G t e u v
   have h:=minor2 R ps u v
   have hh:(t.den*R u v)^2≤(t.den*R u u)*(t.den*R v v):=by
    nlinarith only[mul_nonneg (sq_nonneg (t.den:ℝ)) (sub_nonneg.mpr h)]
   rw[ee,di,di] at hh
   exact_mod_cast hh
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sameRowPSD{n q:ℕ}{a:Array ℕ}(t:Cert n q a)(e:Fin n→V)
 (ps0:((G.adjMatrix ℝ)-(G.adjMatrix ℝ)*ErdosSparseInertia.columns e*kinv t*(ErdosSparseInertia.columns e)ᵀ*(G.adjMatrix ℝ)).PosSemidef)
 (u v:V)(eq:number G e u=number G e v):∀w,G.Adj u w↔G.Adj v w:=by
 have pb:=pairBoundPSD G t e ps0 u v
 have non:¬G.Adj u v:=by
  intro ed
  have b:=pb.2
  rw[←eq,decide_eq_true ed]at b
  simp only[value,if_true] at b
  change (t.den + ErdosSaturatedGram29.diag t (number G e u)) ^ 2 ≤ _ at b
  nlinarith only[t.pd,pb.1,b,mul_pos t.pd t.pd,mul_nonneg t.pd.le pb.1]
 let A:=G.adjMatrix ℝ
 let T:=ErdosSparseInertia.columns e
 let P(c d:ℕ):ℝ:=(t.den:ℝ)⁻¹*(bil t.D c d:ℝ)
 let R:=A-A*T*kinv t*Tᵀ*A
 have ps:R.PosSemidef:=ps0
 have ent(i j:V):R i j=A i j-P (number G e i) (number G e j):=by
  simp only[R,Matrix.sub_apply,P,A,T]
  rw[projEntry]
 have sy(i j:V):R i j=R j i:=by
  have sm:Rᵀ=R:=by rw[←Matrix.conjTranspose_eq_transpose_of_trivial,ps.isHermitian.eq]
  exact (congrFun (congrFun sm i) j).symm
 have pp:∀x,0≤SchurTwins.form (fun i j=>A i j-P (number G e i) (number G e j)) x x:=by
  intro x
  have h:=Matrix.posSemidef_iff_dotProduct_mulVec.mp ps |>.2 x
  simp only[star_trivial,Matrix.mulVec,dotProduct]at h
  unfold SchurTwins.form
  simp only[←ent,←Finset.mul_sum,mul_assoc]
  exact h
 have zz:=SchurTwins.contact_twins A (number G e) P (fun i j=>by rw[←ent,←ent,sy]) pp u v eq (by simp[A]) (by simp[A,non]) (by simp[A])
 intro w
 have z:=zz w
 change (G.adjMatrix ℝ) u w=(G.adjMatrix ℝ) v w at z
 simp only[SimpleGraph.adjMatrix_apply]at z
 by_cases hu:G.Adj u w <;> by_cases hv:G.Adj v w <;> simp_all
section Label
variable {g m:ℕ}(t:Cert n q a)(e:Fin n→V)(be:fits G e (raw n a))
variable (minimal:∀k,OddLength G k → g ≤ k)
variable (ps0:((G.adjMatrix ℝ)-(G.adjMatrix ℝ)*ErdosSparseInertia.columns e*kinv t*(ErdosSparseInertia.columns e)ᵀ*(G.adjMatrix ℝ)).PosSemidef)
include be minimal ps0 in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCoverPSD(M:Array ℕ)(rows:Array (List ℕ))(ok:∀k:Fin (2^n),RowOK n q g m t M rows k)(u:V):
 ∃i:Fin (n+m),labelBits a M i=number G e u:=by
 let k:Fin (2^n):=⟨number G e u,bound _⟩
 have h:=ok k
 rcases h with h|h|h
 · exact h
 · exact False.elim (shortAtNo G (by omega) (actualOne G e be u) minimal _ h)
 · exact False.elim ((not_lt_of_ge (pairBoundPSD G t e ps0 u u).1) h)
include be minimal ps0 in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCoverPSD(M zero one:Array ℕ)(bad:Array (List ℕ))
 (ok:∀i j:Fin m,∀b,PairOK n q g m t M zero one bad i j b)
 (i j:Fin m)(ne:i≠j)(u v:V)(hu:number G e u=external m M i)(hv:number G e v=external m M j):
 (if decide (G.Adj u v) then cell one i.val j.val else cell zero i.val j.val)=true:=by
 let b:=decide (G.Adj u v)
 rcases ok i j b with h|h|h|h
 · exact False.elim (ne h)
 · exact h
 · have hh:=OddAnchorBase29.actualPair G e be u v
   rw[hu,hv]at hh
   exact False.elim (shortAtNo G (by omega) hh minimal _ h)
 · have hh:=(pairBoundPSD G t e ps0 u v).2
   rw[hu,hv]at hh;exact False.elim ((not_lt_of_ge hh) h)

end Label
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem finishPSD{n q g m:ℕ}{a:Array ℕ}(t:Cert n q a)(hn:0<n)(e:Fin n→V)(be:fits G e (raw n a))
 (minimal:∀k,OddLength G k → g ≤ k)
 (ps0:((G.adjMatrix ℝ)-(G.adjMatrix ℝ)*ErdosSparseInertia.columns e*kinv t*(ErdosSparseInertia.columns e)ᵀ*(G.adjMatrix ℝ)).PosSemidef)
 (M zero one both:Array ℕ)(rows bad:Array (List ℕ))
 (boundA:∀i:Fin n,a[i.val]?.getD 0<2^n)
 (distinct:Function.Injective (labelBits (n:=n) (m:=m) a M))
 (rowOK:∀k:Fin (2^n),RowOK n q g m t M rows k)
 (pairOK:∀i j:Fin m,∀b,PairOK n q g m t M zero one bad i j b)
 (comp:∀i j:Fin m, CliqueCover29.compat m both i j=(cell zero i.val j.val || cell one i.val j.val))
 (sy:∀i j,CliqueCover29.compat m both i j=CliqueCover29.compat m both j i)
 (no:∀i,CliqueCover29.compat m both i i=false)
 (roots:Array ℕ)(cn:Array CliqueCover29.Node)
 (cOK:∀k:Fin cn.size,CliqueCover29.valid m both roots cn k.val)
 (ck:ℕ)(ckin:ck<cn.size)(cfull:∀i:Fin m,i∈CliqueCover29.sites m (cn[ck]?.getD default).mask)
 (trees:Array (OddMapTree29.Node (n+m)))(ix:Array ℕ)
 (treeOK:∀k:Fin trees.size,OddMapTree29.Valid (g:=g) (required n m) (fixed n m a M zero one) trees k.val)
 (rootOK:∀r:Fin roots.size,RootOK n m a M one roots ix trees r):
 ∃f:V→Fin 5,∀u v,G.Adj u v → (f v=f u+1∨f u=f v+1):=by
 classical
 let lab(u:V):Fin (n+m):=Classical.choose (rowCoverPSD G t e be minimal ps0 M rows rowOK u)
 have labEq(u:V):labelBits a M (lab u)=number G e u:=Classical.choose_spec (rowCoverPSD G t e be minimal ps0 M rows rowOK u)
 have anc(i:Fin n):lab (e i)=front n m i:=by
  apply distinct
  rw[labEq,anchorNumber G e be boundA]
  simp only[labelBits,front,i.isLt,if_true]
 let T:Finset (Fin (n+m)):=univ.image lab
 have pre(i:Fin (n+m))(hi:i∈T):∃u:V,lab u=i:=by
  obtain ⟨u,_,h⟩:=mem_image.mp hi;exact ⟨u,h⟩
 let rep(i:Fin (n+m)):V:=if h:i∈T then Classical.choose (pre i h) else e ⟨0,hn⟩
 have rlab(i:Fin (n+m))(hi:i∈T):lab (rep i)=i:=by
  simp only[rep,dif_pos hi];exact Classical.choose_spec (pre i hi)
 have rnum(i:Fin (n+m))(hi:i∈T):number G e (rep i)=labelBits a M i:=by
  rw[←labEq,rlab i hi]
 let E(i j:Fin (n+m)):Prop:=G.Adj (rep i) (rep j)
 have labT(u:V):lab u∈T:=mem_image.mpr ⟨u,mem_univ _,rfl⟩
 have rreq(i:Fin (n+m))(hr:required n m i=true):i∈T:=by
  have h:i.val<n:=of_decide_eq_true hr
  let j:Fin n:=⟨i.val,h⟩
  have ef:front n m j=i:=Fin.ext rfl
  rw[←ef,←anc];exact labT _
 have anchorEdge(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(h:i.val<n):
 E i j ↔ (labelBits a M j).testBit i.val=true:=by
  let l:Fin n:=⟨i.val,h⟩
  have rw1:number G e (rep i)=number G e (e l):=by
   rw[rnum i hi,anchorNumber G e be boundA]
   simp only[labelBits,h,if_true,l]
  have z:=sameRowPSD G t e ps0 (rep i) (e l) rw1 (rep j)
  exact z.trans ((bit G e (rep j) l).symm.trans (by rw[rnum j hj]))
 have anchorSym(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(h:i.val<n):
 E i j↔full n m a M one i j=true:=by
  rw[anchorEdge i j hi hj h]
  by_cases hjn:j.val<n
  · have eq:raw n a ⟨i.val,h⟩ ⟨j.val,hjn⟩=raw n a ⟨j.val,hjn⟩ ⟨i.val,h⟩:=by
     apply Bool.eq_iff_iff.mpr
     exact (be _ _).symm.trans ((G.adj_comm _ _).trans (be _ _))
    simpa only[full,sourceN,dif_pos h,dif_pos hjn,labelBits,if_pos hjn,raw,cell] using congrArg (·=true) eq.symm |>.to_iff
  · simp only[full,sourceN,dif_pos h,dif_neg hjn,labelBits,if_neg hjn,external]
 have pairPresent(i j:Fin m)(hi:back n m i∈T)(hj:back n m j∈T)(ne:i≠j):
 (if decide (E (back n m i) (back n m j)) then cell one i.val j.val else cell zero i.val j.val)=true:=by
  apply pairCoverPSD G t e be minimal ps0 M zero one bad pairOK i j ne
  · rw[rnum _ hi];simp [labelBits,back,external]
  · rw[rnum _ hj];simp [labelBits,back,external]
 have upper(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(ed:E i j):full n m a M one i j=true:=by
  by_cases h:i.val<n
  · exact (anchorSym i j hi hj h).mp ed
  by_cases h':j.val<n
  · have z:full n m a M one j i=true:=(anchorSym j i hj hi h').mp ed.symm
    simpa only[full,sourceN,dif_neg h,dif_pos h'] using z
  let u:Fin m:=⟨i.val-n,by omega⟩
  let v:Fin m:=⟨j.val-n,by omega⟩
  have ei:back n m u=i:=Fin.ext (by simp[back,u];omega)
  have ej:back n m v=j:=Fin.ext (by simp[back,v];omega)
  have ne:u≠v:=by
   intro eq
   have same:i=j:=ei.symm.trans (eq ▸ ej)
   exact G.loopless.irrefl _ (same ▸ ed)
  have z:=pairPresent u v (ei ▸ hi) (ej ▸ hj) ne
  rw[ei,ej,decide_eq_true ed]at z
  simp only[if_true]at z
  simpa only[full,sourceN,dif_neg h,dif_neg h',raw,u,v] using z
 have must(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(ed:fixed n m a M zero one i j=true):E i j:=by
  by_cases h:i.val<n
  · apply (anchorSym i j hi hj h).mpr
    by_cases h':j.val<n
    · simpa only[fixed,full,sourceN,dif_pos h,dif_pos h'] using ed
    · simpa only[fixed,full,sourceN,dif_pos h,dif_neg h'] using ed
  by_cases h':j.val<n
  · apply Adj.symm;apply (anchorSym j i hj hi h').mpr
    simpa only[fixed,full,sourceN,dif_neg h,dif_pos h'] using ed
  let u:Fin m:=⟨i.val-n,by omega⟩
  let v:Fin m:=⟨j.val-n,by omega⟩
  have ei:back n m u=i:=Fin.ext (by simp[back,u];omega)
  have ej:back n m v=j:=Fin.ext (by simp[back,v];omega)
  have ed':cell one u.val v.val=true∧cell zero u.val v.val=false:=by
   simpa only[fixed,sourceN,dif_neg h,dif_neg h',Bool.and_eq_true,Bool.not_eq_true',u,v] using ed
  have ne:u≠v:=by
   intro eq
   have z:=no u
   rw[comp]at z
   have eo:=ed'.1
   rw[←eq]at eo
   simp[eo]at z
  by_contra ff
  have z:=pairPresent u v (ei ▸ hi) (ej ▸ hj) ne
  rw[ei,ej,decide_eq_false ff]at z
  simp[ed'.2]at z
 let S:Finset (Fin m):=univ.filter fun i=>back n m i∈T
 have sc:CliqueCover29.Cliq m both S:=by
  intro i hi j hj ne
  have p:=pairPresent i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 ne
  rw[comp]
  cases cc:decide (E (back n m i) (back n m j)) <;> simp_all
 obtain ⟨r,rr⟩:=CliqueCover29.covers m both roots cn sy no cOK ck ckin cfull S sc
 let k:=ix[r.val]?.getD 0
 have rk:=rootOK r
 have tk:k<trees.size:=rk.1
 have sub:T⊆CliqueCover29.sites (n+m) (trees[k]?.getD default).mask:=by
  intro i hi
  apply rk.2.1
  by_cases h:i.val<n
  · simp[h]
  · simp only[dif_neg h]
    let j:Fin m:=⟨i.val-n,by omega⟩
    apply rr
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change back n m j∈T
    have eq:back n m j=i:=by apply Fin.ext;simp[back,j];omega
    rw[eq];exact hi
 have dom:∀i∈T,∀j∈T,E i j→OddMapTree29.edge (trees[k]?.getD default) i j=true:=by
  intro i hi j hj ed;exact rk.2.2 i j (upper i j hi hj ed)
 have short:OddMapTree29.NoShort g T E:=by
  intro s l od lt _ chain
  have hc:List.IsChain (fun i j=>decide (E i j)=true) (s::l++[s]):=chain.imp (fun _ _ h=>decide_eq_true h)
  exact shortNo G rep (A:=fun i j=>decide (E i j)) (fun i j=>by simp[E]) minimal s l hc od lt
 obtain ⟨f,hm⟩:=OddMapTree29.sound (required n m) (fixed n m a M zero one) trees treeOK T E (fun _ _ h=>h.symm) rreq (fun i hi j hj=>must i j hi hj) short k tk sub dom
 refine ⟨fun u=>f (lab u),?_⟩
 intro u v ed
 have uu:number G e (rep (lab u))=number G e u:=by rw[rnum _ (labT u),labEq]
 have vv:number G e (rep (lab v))=number G e v:=by rw[rnum _ (labT v),labEq]
 have h:=((sameRowPSD G t e ps0 (rep (lab u)) u uu v).mpr ed).symm
 have h':= ((sameRowPSD G t e ps0 (rep (lab v)) v vv (rep (lab u))).mpr h).symm
 exact stepFive _ _ (hm _ (labT u) _ (labT v) h')
end OddAnchorPSD29
end

/- Module OddSignRemainder29 -/
section
namespace OddSignRemainder29
open Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem signOuter{V:Type*}(K:V→V→ℤ)(sy:∀u v,K u v=K v u)
 (di:∀u,K u u=0∨K u u=1)
 (minor:∀u v,(K u v)^2≤K u u*K v v)
 (odd:∀u v,K u u=1→K v v=1→K u v%2=1)
 (tri:∀u v w,K u u=1→K v v=1→K w w=1→0≤K u v*K v w*K u w):
 ∃z:V→ℤ,∀u v,K u v=z u*z v:=by
 classical
 have zero(u v:V)(h:K u u=0):K u v=0:=by
  have p:=minor u v;rw[h,zero_mul]at p;nlinarith only[p,sq_nonneg (K u v)]
 have unit(u v:V)(a:K u u=1)(b:K v v=1):K u v=1∨K u v= -1:=by
  have p:=minor u v;rw[a,b,one_mul]at p
  have lo:-1≤K u v:=by by_contra! h;nlinarith only[p,show K u v≤ -2 by omega,mul_nonneg (show 0≤ -K u v-2 by omega) (show 0≤ -K u v+2 by omega)]
  have hi:K u v≤1:=by by_contra! h;nlinarith only[p,show 2≤K u v by omega,mul_nonneg (show 0≤K u v-2 by omega) (show 0≤K u v+2 by omega)]
  have o:=odd u v a b
  omega
 by_cases h:∃w,K w w=1
 · obtain ⟨w,hw⟩:=h
   refine ⟨fun u=>K u w,?_⟩
   intro u v
   change K u v=K u w*K v w
   rcases di u with a|a
   · rw[zero u v a,zero u w a,zero_mul]
   rcases di v with b|b
   · rw[sy u v,zero v u b,zero v w b,mul_zero]
   have t:=tri u v w a b hw
   rcases unit u v a b with c|c <;> rcases unit v w b hw with d|d <;> rcases unit u w a hw with f|f <;> norm_num[c,d,f] at t <;> norm_num[c,d,f]
 · push Not at h
   refine ⟨fun _=>0,?_⟩
   intro u v
   rcases di u with a|a
   · rw[zero u v a,zero_mul]
   · exact False.elim (h u a)

open scoped Matrix
open SimpleGraph ErdosSparseInertia ErdosSeedContact ErdosOddContacts ErdosSaturatedGram29
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
variable {n q:ℕ}{a:Array ℕ}(t:Cert n q a)(e:Fin n→V)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def intK(u v:V):ℤ:=value t (number G e u) (number G e v) (decide (G.Adj u v))
omit [Fintype V] [DecidableEq V] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem intDiag(u:V):intK G t e u u=ErdosSaturatedGram29.diag t (number G e u):=by
 simp only[intK,decide_eq_false (G.loopless.irrefl u),value,Bool.false_eq_true,if_false,zero_sub,ErdosSaturatedGram29.diag]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem intSym(u v:V):intK G t e u v=intK G t e v u:=by
 let A:=G.adjMatrix ℝ
 let T:=columns e
 let R:=A-A*T*kinv t*Tᵀ*A
 have atp:Aᵀ=A:=by rw[←conjTranspose_eq_transpose_of_trivial,(G.isHermitian_adjMatrix ℝ).eq]
 have sy:Rᵀ=R:=by
  dsimp only[R];simp only[Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose,(inverse t).1,atp,Matrix.mul_assoc]
 have sv:R u v=R v u:=congrFun (congrFun sy v) u
 have a:=scaledEntry G t e u v
 have b:=scaledEntry G t e v u
 change (t.den:ℝ)*R u v=(intK G t e u v:ℝ) at a
 change (t.den:ℝ)*R v u=(intK G t e v u:ℝ) at b
 rw[sv,b]at a;exact_mod_cast a.symm
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem psdOfOuter(z:V→ℤ)(h:∀u v,intK G t e u v=z u*z v):
 ((G.adjMatrix ℝ)-(G.adjMatrix ℝ)*columns e*kinv t*(columns e)ᵀ*(G.adjMatrix ℝ)).PosSemidef:=by
 let A:=G.adjMatrix ℝ
 let T:=columns e
 let R:=A-A*T*kinv t*Tᵀ*A
 let f(u:V):ℝ:=z u
 have eq:R=(t.den:ℝ)⁻¹ • vecMulVec f f:=by
  ext u v
  have h0:=scaledEntry G t e u v
  change (t.den:ℝ)*R u v=(intK G t e u v:ℝ) at h0
  rw[h,Int.cast_mul]at h0
  simp only[Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,f]
  have pd:0<(t.den:ℝ):=by exact_mod_cast t.pd
  field_simp [pd.ne']
  nlinarith only[h0]
 have hp:0≤(t.den:ℝ)⁻¹:=inv_nonneg.mpr (by exact_mod_cast t.pd.le)
 have pos:(vecMulVec f f).PosSemidef:=by simpa only[star_trivial] using posSemidef_vecMulVec_self_star f
 change R.PosSemidef;rw[eq];exact pos.smul hp
end OddSignRemainder29
end

/- Module OddPathLong29 -/
section
namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem subpath12 {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→p.length≤n)(hh:13≤p.length)(i j:Fin 12):
 G.Adj (p.getVert i.val) (p.getVert j.val) ↔ i.val+1=j.val ∨ j.val+1=i.val:=by
 constructor
 · intro h
   by_contra! no
   have ne:i.val≠j.val:=fun e=>G.irrefl (e ▸ h)
   rcases lt_or_gt_of_ne ne with a|a
   · exact noChord G p ho hm (by omega:i.val+1<j.val) (by omega) (by omega) h
   · exact noChord G p ho hm (by omega:j.val+1 < i.val) (by omega) (by omega) h.symm
 · rintro (eq|eq)
   · exact eq ▸ p.adj_getVert_succ (by omega:i.val<p.length)
   · exact eq ▸ (p.adj_getVert_succ (by omega:j.val<p.length)).symm
end ErdosShortestOdd
namespace OddPathLong29
open scoped Matrix
open SimpleGraph Matrix ErdosSparseInertia ErdosSeedContact ErdosSaturatedGram29 ErdosShortestOdd ErdosFiniteObstruction
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem lower{n q:ℕ}{a:Array ℕ}(t:Cert n q a)(e:Fin n→V)(be:fits G e (raw n a)):
 q≤{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard:=by
 let A:=G.adjMatrix ℝ
 let J:=columns e
 let B:=realMat t.W
 apply countMatrix A (G.isHermitian_adjMatrix ℝ) (J*B)
 intro x hx
 have pc:Jᵀ*A*J=realMat (mat n a):=principalEq G e be
 have eq:(J*B)ᵀ*A*(J*B)=Bᵀ*(realMat (mat n a))*B:=by
  have h:=congrArg (fun M=>Bᵀ*M*B) pc
  simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using h
 rw[eq];exact negative t x hx
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def C11 : Array ℕ := #[1026,5,10,20,40,80,160,320,640,1280,513]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def C11Cert : Cert 11 6 C11 where
 D := ar 11 11 #[#[-1,1,1,-1,-1,1,1,-1,-1,1,1],#[1,-1,1,1,-1,-1,1,1,-1,-1,1],#[1,1,-1,1,1,-1,-1,1,1,-1,-1],#[-1,1,1,-1,1,1,-1,-1,1,1,-1],#[-1,-1,1,1,-1,1,1,-1,-1,1,1],#[1,-1,-1,1,1,-1,1,1,-1,-1,1],#[1,1,-1,-1,1,1,-1,1,1,-1,-1],#[-1,1,1,-1,-1,1,1,-1,1,1,-1],#[-1,-1,1,1,-1,-1,1,1,-1,1,1],#[1,-1,-1,1,1,-1,-1,1,1,-1,1],#[1,1,-1,-1,1,1,-1,-1,1,1,-1]]
 den := 2
 pd := by decide
 symm := by decide +kernel
 inv := by decide +kernel
 W := ar 11 6 #[#[1,-1,1,-1,1,-1],#[-1,0,0,0,0,-1],#[0,1,-1,1,-1,1],#[0,-1,0,0,0,1],#[0,0,1,-1,1,-1],#[0,0,-1,0,0,-1],#[0,0,0,1,-1,1],#[0,0,0,-1,0,1],#[0,0,0,0,1,-1],#[0,0,0,0,-1,-1],#[0,0,0,0,0,1]]
 d := vals 6 #[2,2,2,2,2,2]
 positive := by decide +kernel
 gram := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def P12 : Array ℕ := #[2,5,10,20,40,80,160,320,640,1280,2560,1024]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def P12Cert : Cert 12 6 P12 where
 D := ar 12 12 #[#[0,1,0,-1,0,1,0,-1,0,1,0,-1],#[1,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,0,-1,0,1,0,-1,0,1],#[-1,0,1,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,1,0,-1,0,1,0,-1],#[1,0,-1,0,1,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1,0,-1,0,1],#[-1,0,1,0,-1,0,1,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,1,0,-1],#[1,0,-1,0,1,0,-1,0,1,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,1],#[-1,0,1,0,-1,0,1,0,-1,0,1,0]]
 den := 1
 pd := by decide
 symm := by decide +kernel
 inv := by decide +kernel
 W := ar 12 6 #[#[1,-1,1,-1,1,-1],#[-1,0,0,0,0,0],#[0,1,-1,1,-1,1],#[0,-1,0,0,0,0],#[0,0,1,-1,1,-1],#[0,0,-1,0,0,0],#[0,0,0,1,-1,1],#[0,0,0,-1,0,0],#[0,0,0,0,1,-1],#[0,0,0,0,-1,0],#[0,0,0,0,0,1],#[0,0,0,0,0,-1]]
 d := vals 6 #[2,2,2,2,2,2]
 positive := by decide +kernel
 gram := by decide +kernel
end OddPathLong29
end

/- Module OddA7_029 -/
section
namespace OddA7_029
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def A : Array ℕ := #[66,5,10,20,40,80,33]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cert : Cert 7 4 A where
 D := ar 7 7 #[#[-1,1,1,-1,-1,1,1],#[1,-1,1,1,-1,-1,1],#[1,1,-1,1,1,-1,-1],#[-1,1,1,-1,1,1,-1],#[-1,-1,1,1,-1,1,1],#[1,-1,-1,1,1,-1,1],#[1,1,-1,-1,1,1,-1]]
 den := 2
 pd := by decide
 symm := by decide +kernel
 inv := by decide +kernel
 W := ar 7 4 #[#[1,-1,1,-1],#[-1,0,0,-1],#[0,1,-1,1],#[0,-1,0,1],#[0,0,1,-1],#[0,0,-1,-1],#[0,0,0,1]]
 d := vals 4 #[2,2,2,2]
 positive := by decide +kernel
 gram := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def M : Array ℕ := #[0,1,2,4,8,16,32,64]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def zero : Array ℕ := #[254,253,251,247,239,223,191,127]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def one : Array ℕ := #[0,132,10,20,40,80,160,66]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def both : Array ℕ := #[254,253,251,247,239,223,191,127]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def rows : Array (List ℕ) := #[[],[],[],[0,1,7],[],[],[1,2,7],[0,1,7],[],[0,1,2,3,7],[],[0,1,2,3,7],[2,3,7],[0,1,2,3,7],[1,2,7],[0,1,2,3,7],[],[0,6,5,4,7],[1,2,3,4,7],[0,1,7],[],[0,6,5,4,7],[1,2,3,4,7],[0,1,7],[3,4,7],[0,1,2,3,7],[1,2,3,4,7],[0,1,2,3,7],[2,3,7],[0,1,2,3,7],[1,2,3,4,7],[0,1,2,3,7],[],[],[0,1,7,5,6],[0,1,7],[2,3,4,5,7],[2,3,4,5,7],[0,1,7,5,6],[0,1,7],[],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[2,3,4,5,7],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[4,5,7],[0,6,5,4,7],[0,1,7,5,6],[0,1,7],[2,3,4,5,7],[0,6,5,4,7],[0,1,7,5,6],[0,1,7],[3,4,7],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[2,3,4,5,7],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[],[0,6,7],[],[0,1,7],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[3,4,5,6,7],[0,1,2,3,7],[3,4,5,6,7],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[],[0,6,5,4,7],[1,2,3,4,7],[0,1,7],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[3,4,5,6,7],[0,1,2,3,7],[1,2,3,4,7],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[5,6,7],[0,6,7],[0,1,7,5,6],[0,1,7],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[3,4,5,6,7],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[4,5,7],[0,6,5,4,7],[0,1,7,5,6],[0,1,7],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[3,4,5,6,7],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bad : Array (List ℕ) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0,1,2,8,7],[],[],[],[],[],[0,6,5,8,7],[],[],[],[],[],[],[],[],[],[],[],[1,2,3,8,7],[],[],[],[],[],[0,1,7,8,6],[],[],[],[0,1,2,7,8],[],[],[],[],[],[],[],[2,3,4,8,7],[],[],[],[],[],[],[],[],[],[1,2,3,7,8],[],[],[],[],[],[],[],[3,4,5,8,7],[],[],[],[],[],[],[],[],[],[2,3,4,7,8],[],[],[],[],[],[],[],[4,5,6,8,7],[],[],[],[0,6,5,7,8],[],[],[],[],[],[3,4,5,7,8],[],[],[],[],[],[],[],[],[],[],[],[0,1,8,7,6],[],[],[],[],[],[4,5,6,7,8],[],[],[],[]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def roots : Array ℕ := #[255]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cn : Array CliqueCover29.Node := #[{mask:=255,root:=some 0,pivot:=0,child:=#[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def trees : Array (OddMapTree29.Node 15) := #[{mask:=32767,upper:=#[322,517,1034,2068,4136,8272,16417,0,16897,1282,2564,5128,10256,20512,8512],colors:=some #[0,1,0,1,2,3,4,0,1,0,1,2,3,4,0],cycle:=[],delV:=[],delE:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ix : Array ℕ := #[0]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck0 : ∀j : Fin 64, RowOK 7 4 7 8 cert M rows ⟨(j.val+0),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck64 : ∀j : Fin 64, RowOK 7 4 7 8 cert M rows ⟨(j.val+64),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck : ∀j : Fin 128, RowOK 7 4 7 8 cert M rows ⟨j.val,by omega⟩ := by
 intro j
 by_cases h0 : j.val < 64
 · have z := rowCheck0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 have z := rowCheck64 ⟨j.val-64,by omega⟩
 have eq : j.val-64+64=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck0 : ∀j : Fin 1, ∀k:Fin 8,∀b:Bool,PairOK 7 4 7 8 cert M zero one bad ⟨(j.val+0),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck1 : ∀j : Fin 1, ∀k:Fin 8,∀b:Bool,PairOK 7 4 7 8 cert M zero one bad ⟨(j.val+1),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck2 : ∀j : Fin 1, ∀k:Fin 8,∀b:Bool,PairOK 7 4 7 8 cert M zero one bad ⟨(j.val+2),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck3 : ∀j : Fin 1, ∀k:Fin 8,∀b:Bool,PairOK 7 4 7 8 cert M zero one bad ⟨(j.val+3),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck4 : ∀j : Fin 1, ∀k:Fin 8,∀b:Bool,PairOK 7 4 7 8 cert M zero one bad ⟨(j.val+4),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck5 : ∀j : Fin 1, ∀k:Fin 8,∀b:Bool,PairOK 7 4 7 8 cert M zero one bad ⟨(j.val+5),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck6 : ∀j : Fin 1, ∀k:Fin 8,∀b:Bool,PairOK 7 4 7 8 cert M zero one bad ⟨(j.val+6),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck7 : ∀j : Fin 1, ∀k:Fin 8,∀b:Bool,PairOK 7 4 7 8 cert M zero one bad ⟨(j.val+7),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck : ∀j : Fin 8, ∀k:Fin 8,∀b:Bool,PairOK 7 4 7 8 cert M zero one bad ⟨j.val,by omega⟩ k b := by
 intro j
 by_cases h0 : j.val < 1
 · have z := pairCheck0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h1 : j.val < 2
 · have z := pairCheck1 ⟨j.val-1,by omega⟩
   have eq : j.val-1+1=j.val := by omega
   simpa only[eq] using z
 by_cases h2 : j.val < 3
 · have z := pairCheck2 ⟨j.val-2,by omega⟩
   have eq : j.val-2+2=j.val := by omega
   simpa only[eq] using z
 by_cases h3 : j.val < 4
 · have z := pairCheck3 ⟨j.val-3,by omega⟩
   have eq : j.val-3+3=j.val := by omega
   simpa only[eq] using z
 by_cases h4 : j.val < 5
 · have z := pairCheck4 ⟨j.val-4,by omega⟩
   have eq : j.val-4+4=j.val := by omega
   simpa only[eq] using z
 by_cases h5 : j.val < 6
 · have z := pairCheck5 ⟨j.val-5,by omega⟩
   have eq : j.val-5+5=j.val := by omega
   simpa only[eq] using z
 by_cases h6 : j.val < 7
 · have z := pairCheck6 ⟨j.val-6,by omega⟩
   have eq : j.val-6+6=j.val := by omega
   simpa only[eq] using z
 have z := pairCheck7 ⟨j.val-7,by omega⟩
 have eq : j.val-7+7=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheck0 : ∀j : Fin 1, CliqueCover29.valid 8 both roots cn (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheck : ∀j : Fin 1, CliqueCover29.valid 8 both roots cn j.val := by
 intro j
 exact cliqueCheck0 j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheck0 : ∀j : Fin 1, OddMapTree29.Valid (g:=7) (required 7 8) (fixed 7 8 A M zero one) trees (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheck : ∀j : Fin 1, OddMapTree29.Valid (g:=7) (required 7 8) (fixed 7 8 A M zero one) trees j.val := by
 intro j
 exact treeCheck0 j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheck0 : ∀j : Fin 1, RootOK 7 8 A M one roots ix trees ⟨(j.val+0),by rw[show roots.size=1 by decide];omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheck : ∀j : Fin 1, RootOK 7 8 A M one roots ix trees ⟨j.val,by rw[show roots.size=1 by decide];omega⟩ := by
 intro j
 exact rootCheck0 j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hom {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](e:Fin 7→V)(be:fits G e (raw 7 A))
 (min:∀k,OddLength G k → 7 ≤ k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4):
 ∃f:V→Fin 5,∀u v,G.Adj u v → (f v=f u+1∨f u=f v+1):=by
 apply finish G cert (by omega) e be min cap M zero one both rows bad (by decide +kernel) (by unfold Function.Injective;decide +kernel) rowCheck pairCheck (by decide +kernel) (by decide +kernel) (by decide +kernel) roots cn cliqueCheck 0 (by decide +kernel) (by decide +kernel) trees ix treeCheck rootCheck
end OddA7_029
end

/- Module OddA9_029 -/
section
namespace OddA9_029
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def A : Array ℕ := #[258,5,10,20,40,80,160,320,129]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cert : Cert 9 4 A where
 D := ar 9 9 #[#[1,1,-1,-1,1,1,-1,-1,1],#[1,1,1,-1,-1,1,1,-1,-1],#[-1,1,1,1,-1,-1,1,1,-1],#[-1,-1,1,1,1,-1,-1,1,1],#[1,-1,-1,1,1,1,-1,-1,1],#[1,1,-1,-1,1,1,1,-1,-1],#[-1,1,1,-1,-1,1,1,1,-1],#[-1,-1,1,1,-1,-1,1,1,1],#[1,-1,-1,1,1,-1,-1,1,1]]
 den := 2
 pd := by decide
 symm := by decide +kernel
 inv := by decide +kernel
 W := ar 9 4 #[#[1,-1,1,-1],#[-1,0,0,0],#[0,1,-1,1],#[0,-1,0,0],#[0,0,1,-1],#[0,0,-1,0],#[0,0,0,1],#[0,0,0,-1],#[0,0,0,0]]
 d := vals 4 #[2,2,2,2]
 positive := by decide +kernel
 gram := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def M : Array ℕ := #[0]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def zero : Array ℕ := #[0]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def one : Array ℕ := #[0]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def both : Array ℕ := #[0]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def rows : Array (List ℕ) := #[[],[],[],[0,1,9],[],[],[1,2,9],[0,1,9],[],[0,1,2,3,9],[],[0,1,2,3,9],[2,3,9],[0,1,2,3,9],[1,2,9],[0,1,2,3,9],[],[0,8,7,6,5,4,9],[1,2,3,4,9],[0,1,9],[],[0,8,7,6,5,4,9],[1,2,3,4,9],[0,1,9],[3,4,9],[0,1,2,3,9],[1,2,3,4,9],[0,1,2,3,9],[2,3,9],[0,1,2,3,9],[1,2,3,4,9],[0,1,2,3,9],[],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[3,4,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[],[0,8,7,6,9],[1,2,3,4,5,6,9],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[3,4,5,6,9],[0,1,2,3,9],[1,2,3,4,5,6,9],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[],[0,8,7,6,5,4,9],[1,2,3,4,5,6,9],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[3,4,5,6,9],[0,1,2,3,9],[1,2,3,4,5,6,9],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[5,6,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[3,4,5,6,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[3,4,5,6,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[],[],[0,1,9,7,8],[0,1,9],[2,3,4,5,6,7,9],[2,3,4,5,6,7,9],[0,1,9,7,8],[0,1,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[4,5,6,7,9],[0,8,7,6,5,4,9],[0,1,9,7,8],[0,1,9],[2,3,4,5,6,7,9],[0,8,7,6,5,4,9],[0,1,9,7,8],[0,1,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,6,7,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[4,5,6,7,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,6,7,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[6,7,9],[0,8,7,6,9],[0,1,9,7,8],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[4,5,6,7,9],[0,8,7,6,5,4,9],[0,1,9,7,8],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[5,6,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[4,5,6,7,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[],[0,8,9],[],[0,1,9],[0,1,2,9,8],[0,1,2,9,8],[0,1,2,9,8],[0,1,2,9,8],[3,4,5,6,7,8,9],[0,1,2,3,9],[3,4,5,6,7,8,9],[0,1,2,3,9],[0,1,2,9,8],[0,1,2,3,9],[0,1,2,9,8],[0,1,2,3,9],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[3,4,5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[],[0,8,7,6,9],[1,2,3,4,5,6,9],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[3,4,5,6,7,8,9],[0,1,2,3,9],[1,2,3,4,5,6,9],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[3,4,5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[7,8,9],[0,8,9],[0,1,9,7,8],[0,1,9],[0,1,2,9,8],[0,1,2,9,8],[0,1,2,9,8],[0,1,2,9,8],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[6,7,9],[0,8,7,6,9],[0,1,9,7,8],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bad : Array (List ℕ) := #[[],[]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def roots : Array ℕ := #[1]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cn : Array CliqueCover29.Node := #[{mask:=1,root:=some 0,pivot:=0,child:=#[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def trees : Array (OddMapTree29.Node 10) := #[{mask:=1023,upper:=#[258,5,10,20,40,80,160,320,129,0],colors:=some #[0,1,0,1,0,1,2,3,4,0],cycle:=[],delV:=[],delE:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ix : Array ℕ := #[0]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck0 : ∀j : Fin 64, RowOK 9 4 9 1 cert M rows ⟨(j.val+0),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck64 : ∀j : Fin 64, RowOK 9 4 9 1 cert M rows ⟨(j.val+64),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck128 : ∀j : Fin 64, RowOK 9 4 9 1 cert M rows ⟨(j.val+128),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck192 : ∀j : Fin 64, RowOK 9 4 9 1 cert M rows ⟨(j.val+192),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck256 : ∀j : Fin 64, RowOK 9 4 9 1 cert M rows ⟨(j.val+256),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck320 : ∀j : Fin 64, RowOK 9 4 9 1 cert M rows ⟨(j.val+320),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck384 : ∀j : Fin 64, RowOK 9 4 9 1 cert M rows ⟨(j.val+384),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck448 : ∀j : Fin 64, RowOK 9 4 9 1 cert M rows ⟨(j.val+448),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck : ∀j : Fin 512, RowOK 9 4 9 1 cert M rows ⟨j.val,by omega⟩ := by
 intro j
 by_cases h0 : j.val < 64
 · have z := rowCheck0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h64 : j.val < 128
 · have z := rowCheck64 ⟨j.val-64,by omega⟩
   have eq : j.val-64+64=j.val := by omega
   simpa only[eq] using z
 by_cases h128 : j.val < 192
 · have z := rowCheck128 ⟨j.val-128,by omega⟩
   have eq : j.val-128+128=j.val := by omega
   simpa only[eq] using z
 by_cases h192 : j.val < 256
 · have z := rowCheck192 ⟨j.val-192,by omega⟩
   have eq : j.val-192+192=j.val := by omega
   simpa only[eq] using z
 by_cases h256 : j.val < 320
 · have z := rowCheck256 ⟨j.val-256,by omega⟩
   have eq : j.val-256+256=j.val := by omega
   simpa only[eq] using z
 by_cases h320 : j.val < 384
 · have z := rowCheck320 ⟨j.val-320,by omega⟩
   have eq : j.val-320+320=j.val := by omega
   simpa only[eq] using z
 by_cases h384 : j.val < 448
 · have z := rowCheck384 ⟨j.val-384,by omega⟩
   have eq : j.val-384+384=j.val := by omega
   simpa only[eq] using z
 have z := rowCheck448 ⟨j.val-448,by omega⟩
 have eq : j.val-448+448=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck0 : ∀j : Fin 1, ∀k:Fin 1,∀b:Bool,PairOK 9 4 9 1 cert M zero one bad ⟨(j.val+0),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck : ∀j : Fin 1, ∀k:Fin 1,∀b:Bool,PairOK 9 4 9 1 cert M zero one bad ⟨j.val,by omega⟩ k b := by
 intro j
 exact pairCheck0 j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheck0 : ∀j : Fin 1, CliqueCover29.valid 1 both roots cn (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheck : ∀j : Fin 1, CliqueCover29.valid 1 both roots cn j.val := by
 intro j
 exact cliqueCheck0 j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheck0 : ∀j : Fin 1, OddMapTree29.Valid (g:=9) (required 9 1) (fixed 9 1 A M zero one) trees (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheck : ∀j : Fin 1, OddMapTree29.Valid (g:=9) (required 9 1) (fixed 9 1 A M zero one) trees j.val := by
 intro j
 exact treeCheck0 j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheck0 : ∀j : Fin 1, RootOK 9 1 A M one roots ix trees ⟨(j.val+0),by rw[show roots.size=1 by decide];omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheck : ∀j : Fin 1, RootOK 9 1 A M one roots ix trees ⟨j.val,by rw[show roots.size=1 by decide];omega⟩ := by
 intro j
 exact rootCheck0 j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hom {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](e:Fin 9→V)(be:fits G e (raw 9 A))
 (min:∀k,OddLength G k → 9 ≤ k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4):
 ∃f:V→Fin 5,∀u v,G.Adj u v → (f v=f u+1∨f u=f v+1):=by
 apply finish G cert (by omega) e be min cap M zero one both rows bad (by decide +kernel) (by unfold Function.Injective;decide +kernel) rowCheck pairCheck (by decide +kernel) (by decide +kernel) (by decide +kernel) roots cn cliqueCheck 0 (by decide +kernel) (by decide +kernel) trees ix treeCheck rootCheck
end OddA9_029
end

/- Module OddCycleRoute29 -/
section
namespace OddCycleRoute29
open SimpleGraph ErdosShortestOdd ErdosSeedContact ErdosFiniteObstruction OddPathLong29
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def IsC5(G:SimpleGraph V):Prop:=∃f:V→Fin 5,∀u v,G.Adj u v → (f v=f u+1∨f u=f v+1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def No5(G:SimpleGraph V):Prop:=∀v:V,¬∃ b c d e:V,[v,b,c,d,e].Nodup∧G.Adj v b∧G.Adj b c∧G.Adj c d∧G.Adj d e∧G.Adj e v
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem bip(G:SimpleGraph V)(h:G.Colorable 2):IsC5 G:=by
 obtain ⟨f⟩:=h
 let wide(i:Fin 2):Fin 5:=⟨i.val,by omega⟩
 have he:∀i j:Fin 2,i≠j→(wide j=wide i+1∨wide i=wide j+1):=by decide +kernel
 exact ⟨fun v=>wide (f v),fun u v h=>he _ _ (f.valid h)⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem resize{n m:ℕ}(e:Fin n ↪ V)(be:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)(eq:n=m):
 ∃f:Fin m ↪ V,∀i j,G.Adj (f i) (f j) ↔ CycleAdj m i.val j.val:=by
 subst m;exact ⟨e,be⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem route(tri:G.CliqueFree 3)(no5:No5 G)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5)
 (c7:∀e:Fin 7→V,fits G e (raw 7 OddA7_029.A)→(∀k,OddLength G k → 7 ≤ k)→IsC5 G)
 (c9:∀e:Fin 9→V,fits G e (raw 9 OddA9_029.A)→(∀k,OddLength G k → 9 ≤ k)→IsC5 G):IsC5 G:=by
 classical
 by_cases bi:G.Colorable 2
 · exact bip G bi
 obtain ⟨v,p,od,min⟩:=existsMinimal G bi
 obtain ⟨e,be⟩:=closedEmbedding G p od min
 have not1:p.length≠1:=by
  intro eq
  obtain ⟨f,h⟩:=resize G e be eq
  have ed:G.Adj (f 0) (f 0):=(h 0 0).mpr (by decide)
  exact G.irrefl ed
 have not3:p.length≠3:=by
  intro eq
  obtain ⟨f,h⟩:=resize G e be eq
  exact tri {f 0,f 1,f 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(h 0 1).mpr (by decide),(h 0 2).mpr (by decide),(h 1 2).mpr (by decide)⟩)
 have not5:p.length≠5:=by
  intro eq
  obtain ⟨f,h⟩:=resize G e be eq
  have nd:[f 0,f 1,f 2,f 3,f 4].Nodup:=by
   simpa only[List.map_cons,List.map_nil] using (List.Nodup.map f.injective (by decide : ([0,1,2,3,4]:List (Fin 5)).Nodup))
  exact no5 (f 0) ⟨f 1,f 2,f 3,f 4,nd,(h 0 1).mpr (by decide),(h 1 2).mpr (by decide),(h 2 3).mpr (by decide),(h 3 4).mpr (by decide),(h 4 0).mpr (by decide)⟩
 have not11:p.length≠11:=by
  intro eq
  obtain ⟨f,h⟩:=resize G e be eq
  have z:∀i j:Fin 11,CycleAdj 11 i.val j.val↔raw 11 C11 i j=true:=by decide +kernel
  have lb:=lower G C11Cert f (fun i j=>(h i j).trans (z i j))
  omega
 have short:¬13≤p.length:=by
  intro hh
  have z:∀i j:Fin 12,(i.val+1=j.val∨j.val+1=i.val)↔raw 12 P12 i j=true:=by decide +kernel
  have lb:=lower G P12Cert (fun i=>p.getVert i.val) (fun i j=>(subpath12 G p od min hh i j).trans (z i j))
  omega
 have cases:p.length=7∨p.length=9:=by obtain ⟨k,hk⟩:=od;omega
 rcases cases with eq|eq
 · obtain ⟨f,h⟩:=resize G e be eq
   have z:∀i j:Fin 7,CycleAdj 7 i.val j.val↔raw 7 OddA7_029.A i j=true:=by decide +kernel
   exact c7 f (fun i j=>(h i j).trans (z i j)) (fun k h=>eq ▸ min k h)
 · obtain ⟨f,h⟩:=resize G e be eq
   have z:∀i j:Fin 9,CycleAdj 9 i.val j.val↔raw 9 OddA9_029.A i j=true:=by decide +kernel
   exact c9 f (fun i j=>(h i j).trans (z i j)) (fun k h=>eq ▸ min k h)
end OddCycleRoute29
end

/- Module OddSelect29 -/
section
namespace OddSelect29
open scoped Matrix
open SimpleGraph ErdosSparseInertia ErdosSeedContact ErdosOddContacts ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddCycleRoute29 ErdosShortestOdd
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
variable {n q:ℕ}{a:Array ℕ}(t:Cert n q a)(e:Fin n→V)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem select
 (diag:∀u:V,intK G t e u u= -1∨intK G t e u u=0∨intK G t e u u=1)
 (odd:∀u v:V,intK G t e u u=1→intK G t e v v=1→intK G t e u v%2=1)
 (one:∀u:V,intK G t e u u<0→IsC5 G)
 (two:∀u v:V,0≤ intK G t e u u→0≤ intK G t e v v→
   intK G t e u u*intK G t e v v<(intK G t e u v)^2→IsC5 G)
 (three:∀u v w:V,intK G t e u u=1→intK G t e v v=1→intK G t e w w=1→
   (intK G t e u v)^2≤ 1→(intK G t e v w)^2≤ 1→(intK G t e u w)^2≤ 1→
   intK G t e u v*intK G t e v w*intK G t e u w<0→IsC5 G)
 (psd:((G.adjMatrix ℝ)-(G.adjMatrix ℝ)*columns e*kinv t*(columns e)ᵀ*(G.adjMatrix ℝ)).PosSemidef→IsC5 G):
 IsC5 G:=by
 classical
 by_cases h:∃u,intK G t e u u<0
 · obtain ⟨u,hu⟩:=h;exact one u hu
 push Not at h
 by_cases p:∃u v,intK G t e u u*intK G t e v v<(intK G t e u v)^2
 · obtain ⟨u,v,hh⟩:=p;exact two u v (h u) (h v) hh
 push Not at p
 by_cases tr:∃u v w,intK G t e u u=1∧intK G t e v v=1∧intK G t e w w=1∧
   intK G t e u v*intK G t e v w*intK G t e u w<0
 · obtain ⟨u,v,w,du,dv,dw,ng⟩:=tr
   exact three u v w du dv dw (by simpa only[du,dv,one_mul] using p u v) (by simpa only[dv,dw,one_mul] using p v w) (by simpa only[du,dw,one_mul] using p u w) ng
 push Not at tr
 have ds(u:V):intK G t e u u=0∨intK G t e u u=1:=by
  rcases diag u with x|x|x
  · have :=h u;omega
  · exact Or.inl x
  · exact Or.inr x
 obtain ⟨z,zz⟩:=signOuter (intK G t e) (intSym G t e) ds p odd (fun u v w du dv dw=>tr u v w du dv dw)
 exact psd (psdOfOuter G t e z zz)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def threeCS(a b c:ℕ)(i:Fin 3):ℕ:=if i=0 then a else if i=1 then b else c
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def threeEd(a b c:Bool)(i j:Fin 3):Bool:=
 if i=j then false else if (i=0∧j=1)∨(i=1∧j=0) then a else if (i=1∧j=2)∨(i=2∧j=1) then b else c
omit [Fintype V] [DecidableEq V] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem actualThree(be:fits G e (raw n a))(u v w:V):
 Occurs G (sourceN (raw n a) (threeCS (number G e u) (number G e v) (number G e w))
  (threeEd (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj u w)))):=by
 let r(i:Fin 3):V:=if i=0 then u else if i=1 then v else w
 refine ⟨pickN e r,extendN G e be r _ _ ?_ ?_⟩
 · intro i j;fin_cases j <;> simp [r,threeCS,bit]
 · intro i j;fin_cases i <;> fin_cases j <;> simp[r,threeEd,G.adj_comm v u,G.adj_comm w v,G.adj_comm w u]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
structure Route where
 target:ℕ
 perm:Array ℕ
 short:List ℕ
deriving Inhabited
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def RouteOK{n:ℕ}(hn:0<n)(g:ℕ)(A:Fin n→Fin n→Bool)(targets:Array (Array ℕ))(r:Route):Prop:=
 shortAt hn g A r.short ∨
 (r.target<targets.size∧∀i j:Fin n,A (normalize hn (r.perm[i.val]?.getD 0)) (normalize hn (r.perm[j.val]?.getD 0))=
  raw n (targets[r.target]?.getD #[]) i j)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n:ℕ}(hn:0<n)(g:ℕ)(A:Fin n→Fin n→Bool)(targets:Array (Array ℕ))(r:Route):Decidable (RouteOK hn g A targets r):=by unfold RouteOK;infer_instance
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem routeOK{n g:ℕ}(hn:0<n){A:Fin n→Fin n→Bool}(be:Occurs G A)
 (minimal:∀k,OddLength G k → g ≤ k)(targets:Array (Array ℕ))(r:Route)(ok:RouteOK hn g A targets r)
 (all:∀i:Fin targets.size,Occurs G (raw n (targets[i.val]?.getD #[]))→IsC5 G):IsC5 G:=by
 rcases ok with h|⟨lt,h⟩
 · exact False.elim (shortAtNo G hn be minimal _ h)
 · obtain ⟨e,ed⟩:=be
   exact all ⟨r.target,lt⟩ (pull G ed (fun i=>normalize hn (r.perm[i.val]?.getD 0)) h)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def MaskOK(n g m:ℕ)(a M:Array ℕ)(bad:Array (List ℕ))(k:Fin (2^n)):Prop:=
 (∃i:Fin m,external m M i=k.val) ∨
 shortAt (show 0<n+1 by omega) g (sourceN (raw n a) (oneCS k.val) oneEd) (bad[k.val]?.getD [])
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n g m:ℕ)(a M:Array ℕ)(bad:Array (List ℕ))(k:Fin (2^n)):Decidable (MaskOK n g m a M bad k):=by unfold MaskOK;infer_instance
omit [Fintype V] [DecidableEq V] in
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCover{g m:ℕ}(M:Array ℕ)(bad:Array (List ℕ))(be:fits G e (raw n a))
 (minimal:∀k,OddLength G k → g ≤ k)(ok:∀k:Fin (2^n),MaskOK n g m a M bad k)(u:V):
 ∃i:Fin m,external m M i=number G e u:=by
 let k:Fin (2^n):=⟨number G e u,bound _⟩
 rcases ok k with h|h
 · exact h
 · exact False.elim (shortAtNo G (by omega) (actualOne G e be u) minimal _ h)
end OddSelect29
end

/- Module OddMask729 -/
section
namespace OddMask729
open OddSelect29 ErdosSeedContact ErdosSaturatedGram29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev A := OddA7_029.A
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def M : Array ℕ := #[0,1,2,4,8,16,32,64,66,5,10,20,40,80,33]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bad : Array (List ℕ) := #[[],[],[],[0,1,7],[],[],[1,2,7],[0,1,7],[],[0,1,2,3,7],[],[0,1,2,3,7],[2,3,7],[0,1,2,3,7],[1,2,7],[0,1,2,3,7],[],[0,6,5,4,7],[1,2,3,4,7],[0,1,7],[],[0,6,5,4,7],[1,2,3,4,7],[0,1,7],[3,4,7],[0,1,2,3,7],[1,2,3,4,7],[0,1,2,3,7],[2,3,7],[0,1,2,3,7],[1,2,3,4,7],[0,1,2,3,7],[],[],[0,1,7,5,6],[0,1,7],[2,3,4,5,7],[2,3,4,5,7],[0,1,7,5,6],[0,1,7],[],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[2,3,4,5,7],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[4,5,7],[0,6,5,4,7],[0,1,7,5,6],[0,1,7],[2,3,4,5,7],[0,6,5,4,7],[0,1,7,5,6],[0,1,7],[3,4,7],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[2,3,4,5,7],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[],[0,6,7],[],[0,1,7],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[3,4,5,6,7],[0,1,2,3,7],[3,4,5,6,7],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[],[0,6,5,4,7],[1,2,3,4,7],[0,1,7],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[3,4,5,6,7],[0,1,2,3,7],[1,2,3,4,7],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[5,6,7],[0,6,7],[0,1,7,5,6],[0,1,7],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[3,4,5,6,7],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[4,5,7],[0,6,5,4,7],[0,1,7,5,6],[0,1,7],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[0,1,2,7,6],[3,4,5,6,7],[0,1,2,3,7],[0,1,7,5,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7],[0,1,2,7,6],[0,1,2,3,7]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck0 : ∀p : Fin 64, MaskOK 7 7 15 A M bad ⟨(p.val+0),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck64 : ∀p : Fin 64, MaskOK 7 7 15 A M bad ⟨(p.val+64),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck : ∀p : Fin 128, MaskOK 7 7 15 A M bad ⟨p.val,by omega⟩ := by
 intro p
 by_cases h0 : p.val < 64
 · have z := maskCheck0 ⟨p.val-0,by omega⟩
   have eq : p.val-0+0=p.val := by omega
   simpa only[eq] using z
 have z := maskCheck64 ⟨p.val-64,by omega⟩
 have eq : p.val-64+64=p.val := by omega
 simpa only[eq] using z
end OddMask729
end

/- Module OddOrbit729Data -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev A := OddA7_029.A
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev cert := OddA7_029.cert
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev M := OddMask729.M
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev bad := OddMask729.bad
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev maskCheck := OddMask729.maskCheck
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def dt : Array ℤ := #[0,1,1,1,1,1,1,1,0,0,0,0,0,0,0]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def vt : Array (Array ℤ) := #[#[0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2],#[0,2,1,3,-1,1,-1,1,1,3,1,3,-1,1,-1,1,-2,0,0,2,0,2,0,2,0,2,0,2,0,2],#[0,2,-1,1,1,3,-1,1,-1,1,1,3,1,3,-1,1,0,2,-2,0,0,2,0,2,0,2,0,2,0,2],#[0,2,-1,1,-1,1,1,3,-1,1,-1,1,1,3,1,3,0,2,0,2,-2,0,0,2,0,2,0,2,0,2],#[0,2,1,3,-1,1,-1,1,1,3,-1,1,-1,1,1,3,0,2,0,2,0,2,-2,0,0,2,0,2,0,2],#[0,2,1,3,1,3,-1,1,-1,1,1,3,-1,1,-1,1,0,2,0,2,0,2,0,2,-2,0,0,2,0,2],#[0,2,-1,1,1,3,1,3,-1,1,-1,1,1,3,-1,1,0,2,0,2,0,2,0,2,0,2,-2,0,0,2],#[0,2,-1,1,-1,1,1,3,1,3,-1,1,-1,1,1,3,0,2,0,2,0,2,0,2,0,2,0,2,-2,0],#[0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,-2,0],#[0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0,0,2,0,2,0,2,0,2],#[0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0,0,2,0,2,0,2],#[0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0,0,2,0,2],#[0,2,0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0,0,2],#[0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0],#[0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,-2,0,0,2,0,2,0,2,0,2,-2,0,0,2]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def D(i:Fin 15):ℤ:=dt[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def K(i j:Fin 15)(b:Bool):ℤ:=(vt[i.val]?.getD #[])[2*j.val+(if b then 1 else 0)]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def singSite(i:Fin 7):Fin 15:=⟨i.val+1,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def targets1 : Array (Array ℕ) := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def targets2 : Array (Array ℕ) := #[#[66,5,10,20,40,80,33,256,128],#[322,5,10,20,40,80,33,256,129],#[322,5,266,20,40,80,33,256,133],#[194,5,10,276,40,80,33,257,136],#[194,261,10,276,40,80,33,257,138],#[194,261,10,20,40,80,289,1,66],#[194,261,138,276,40,80,33,5,10]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def targets3 : Array (Array ℕ) := #[#[450,517,10,20,40,80,33,513,1,130],#[450,517,10,20,40,80,33,1,513,258],#[194,261,522,20,40,80,33,1,2,4],#[194,261,522,20,40,80,33,257,642,260],#[194,261,10,532,40,80,33,257,130,8],#[194,261,10,20,552,80,33,1,2,16]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t1 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_0 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,6,5,4,3,2,1,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[0,6,5,4,3,2,1,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[1,0,6,5,4,3,2,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[2,1,0,6,5,4,3,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[3,2,1,0,6,5,4,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[4,3,2,1,0,6,5,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[5,4,3,2,1,0,6,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[6,5,4,3,2,1,0,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,0,6,5,4,3,2,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,1,2,3,4,5,6,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,2,3,4,5,6,0,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[2,3,4,5,6,0,1,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[3,4,5,6,0,1,2,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[4,5,6,0,1,2,3,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,6,5,4,3,2,1,7,8],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_1 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[0,6,5,4,3,2,1,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,1,2,3,4,5,6,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,6,5,4,3,2,1,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[0,6,5,4,3,2,1,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,1,2,3,4,5,6,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,6,5,4,3,2,1,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_2 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[1,0,6,5,4,3,2,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,2,3,4,5,6,0,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,0,6,5,4,3,2,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=5,perm:=#[1,0,6,5,4,3,2,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,2,3,4,5,6,0,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,0,6,5,4,3,2,7,8],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_3 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[2,1,0,6,5,4,3,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[2,3,4,5,6,0,1,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[2,1,0,6,5,4,3,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,1,0,6,5,4,3,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=5,perm:=#[2,1,0,6,5,4,3,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,3,4,5,6,0,1,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_4 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[3,2,1,0,6,5,4,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,1,2,3,4,5,6,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[3,4,5,6,0,1,2,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,2,1,0,6,5,4,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=5,perm:=#[3,2,1,0,6,5,4,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,4,5,6,0,1,2,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_5 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[4,3,2,1,0,6,5,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,6,5,4,3,2,1,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,2,3,4,5,6,0,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,3,2,1,0,6,5,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=5,perm:=#[4,3,2,1,0,6,5,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,5,6,0,1,2,3,7,8],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_6 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[5,4,3,2,1,0,6,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,0,6,5,4,3,2,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[2,3,4,5,6,0,1,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,6,0,1,2,3,4,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,4,3,2,1,0,6,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=5,perm:=#[5,4,3,2,1,0,6,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_7 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[6,5,4,3,2,1,0,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[2,1,0,6,5,4,3,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[3,4,5,6,0,1,2,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,0,1,2,3,4,5,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,5,4,3,2,1,0,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=5,perm:=#[6,5,4,3,2,1,0,7,8],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_8 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,0,6,5,4,3,2,8,7],short:=[]},{target:=5,perm:=#[0,6,5,4,3,2,1,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,1,0,6,5,4,3,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,6,0,1,2,3,4,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=6,perm:=#[2,1,0,6,5,4,3,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=6,perm:=#[1,0,6,5,4,3,2,7,8],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_9 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,1,2,3,4,5,6,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=5,perm:=#[1,0,6,5,4,3,2,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,2,1,0,6,5,4,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,0,1,2,3,4,5,8,7],short:=[]},{target:=6,perm:=#[2,1,0,6,5,4,3,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=6,perm:=#[0,1,2,3,4,5,6,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_10 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,2,3,4,5,6,0,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,1,2,3,4,5,6,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=5,perm:=#[2,1,0,6,5,4,3,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,3,2,1,0,6,5,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=6,perm:=#[0,1,2,3,4,5,6,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=6,perm:=#[1,2,3,4,5,6,0,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_11 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[2,3,4,5,6,0,1,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,2,3,4,5,6,0,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=5,perm:=#[3,2,1,0,6,5,4,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,4,3,2,1,0,6,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=6,perm:=#[1,2,3,4,5,6,0,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=6,perm:=#[2,3,4,5,6,0,1,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_12 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[3,4,5,6,0,1,2,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,3,4,5,6,0,1,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=5,perm:=#[4,3,2,1,0,6,5,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,5,4,3,2,1,0,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=6,perm:=#[2,3,4,5,6,0,1,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=6,perm:=#[3,4,5,6,0,1,2,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_13 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[4,5,6,0,1,2,3,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,6,5,4,3,2,1,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,4,5,6,0,1,2,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=5,perm:=#[5,4,3,2,1,0,6,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=6,perm:=#[3,4,5,6,0,1,2,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=6,perm:=#[0,6,5,4,3,2,1,8,7],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_14 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,6,5,4,3,2,1,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,0,6,5,4,3,2,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,5,6,0,1,2,3,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=5,perm:=#[6,5,4,3,2,1,0,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=6,perm:=#[1,0,6,5,4,3,2,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=6,perm:=#[0,6,5,4,3,2,1,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2 : Array (Array Route) := #[t2_0,t2_1,t2_2,t2_3,t2_4,t2_5,t2_6,t2_7,t2_8,t2_9,t2_10,t2_11,t2_12,t2_13,t2_14]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_0 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,1,2,3,4,5,6,7,8,9],short:=[]},{target:=0,perm:=#[0,1,2,3,4,5,6,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,7]},{target:=0,perm:=#[],short:=[0,1,2,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,7]},{target:=0,perm:=#[],short:=[0,6,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,6,5,4,3,2,1,7,8,9],short:=[]},{target:=0,perm:=#[0,6,5,4,3,2,1,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_1 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,1,2,3,4,5,6,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,1,2,3,4,5,6,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[1,0,6,5,4,3,2,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[1,0,6,5,4,3,2,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,1,2,3,4,5,6,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,7]},{target:=3,perm:=#[0,1,2,3,4,5,6,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,1,2,3,4,5,6,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[0,1,2,3,4,5,6,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,0,6,5,4,3,2,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,0,6,5,4,3,2,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,9,6]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,0,6,5,4,3,2,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,9,6]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_2 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,1,2,3,4,5,6,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,1,2,3,4,5,6,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,2,1,0,6,5,4,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,0,1,2,3,4,5,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_3 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,1,2,3,4,5,6,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,7]},{target:=4,perm:=#[3,2,1,0,6,5,4,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[3,4,5,6,0,1,2,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,7]},{target:=0,perm:=#[],short:=[3,4,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[0,6,5,4,3,2,1,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_4 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[0,1,2,3,4,5,6,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,7]},{target:=0,perm:=#[],short:=[2,3,4,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[3,4,5,6,0,1,2,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,7]},{target:=4,perm:=#[4,5,6,0,1,2,3,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,6,5,4,3,2,1,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_5 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,0,6,5,4,3,2,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,5,6,0,1,2,3,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,6,5,4,3,2,1,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,6,5,4,3,2,1,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=0,perm:=#[],short:=[0,6,5,8,7]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_6 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,6,5,4,3,2,1,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,6,5,4,3,2,1,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,0,6,5,4,3,2,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,8,6]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,0,6,5,4,3,2,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,0,1,2,3,4,5,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[0,6,5,4,3,2,1,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,9]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,6,5,4,3,2,1,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,6,5,4,3,2,1,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,7]},{target:=3,perm:=#[0,6,5,4,3,2,1,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[6,0,1,2,3,4,5,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[6,0,1,2,3,4,5,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0 : Array (Array Route) := #[t3_0_0,t3_0_1,t3_0_2,t3_0_3,t3_0_4,t3_0_5,t3_0_6]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_0 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,1,2,3,4,5,6,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,1,2,3,4,5,6,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[1,0,6,5,4,3,2,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[1,0,6,5,4,3,2,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,1,2,3,4,5,6,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,8]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,1,2,3,4,5,6,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,1,2,3,4,5,6,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[0,1,2,3,4,5,6,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,0,6,5,4,3,2,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,0,6,5,4,3,2,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,9,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,9,6]},{target:=3,perm:=#[1,0,6,5,4,3,2,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_1 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[1,0,6,5,4,3,2,7,8,9],short:=[]},{target:=0,perm:=#[1,0,6,5,4,3,2,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[1,2,3,4,5,6,0,7,8,9],short:=[]},{target:=0,perm:=#[1,2,3,4,5,6,0,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,7]},{target:=0,perm:=#[],short:=[1,2,3,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,9,6]},{target:=0,perm:=#[],short:=[0,1,8,9,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_2 : Array Route := #[{target:=2,perm:=#[0,1,2,3,4,5,6,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,9]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,1,2,3,4,5,6,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[1,2,3,4,5,6,0,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[1,2,3,4,5,6,0,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[2,1,0,6,5,4,3,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[2,1,0,6,5,4,3,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,2,3,4,5,6,0,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,7]},{target:=3,perm:=#[1,2,3,4,5,6,0,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,2,3,4,5,6,0,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[1,2,3,4,5,6,0,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,9,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,1,0,6,5,4,3,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_3 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,1,2,3,4,5,6,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,2,3,4,5,6,0,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,2,3,4,5,6,0,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,3,2,1,0,6,5,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,9,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_4 : Array Route := #[{target:=5,perm:=#[0,1,2,3,4,5,6,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,2,3,4,5,6,0,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,7]},{target:=4,perm:=#[4,3,2,1,0,6,5,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[4,5,6,0,1,2,3,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,9,6]},{target:=0,perm:=#[],short:=[4,5,6,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_5 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,0,6,5,4,3,2,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[1,2,3,4,5,6,0,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,7]},{target:=0,perm:=#[],short:=[3,4,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[4,5,6,0,1,2,3,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,9,6]},{target:=4,perm:=#[5,6,0,1,2,3,4,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_6 : Array Route := #[{target:=2,perm:=#[1,0,6,5,4,3,2,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,0,6,5,4,3,2,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,1,0,6,5,4,3,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,6,0,1,2,3,4,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,9,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,7,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1 : Array (Array Route) := #[t3_1_0,t3_1_1,t3_1_2,t3_1_3,t3_1_4,t3_1_5,t3_1_6]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_0 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,1,2,3,4,5,6,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,1,2,3,4,5,6,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,2,1,0,6,5,4,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,0,1,2,3,4,5,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_1 : Array Route := #[{target:=2,perm:=#[0,1,2,3,4,5,6,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,9]},{target:=3,perm:=#[0,1,2,3,4,5,6,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[1,2,3,4,5,6,0,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[1,2,3,4,5,6,0,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[2,1,0,6,5,4,3,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[2,1,0,6,5,4,3,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,2,3,4,5,6,0,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,8]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,2,3,4,5,6,0,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,2,3,4,5,6,0,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[1,2,3,4,5,6,0,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,9,6]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,1,0,6,5,4,3,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_2 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,9]},{target:=0,perm:=#[],short:=[0,1,2,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[2,1,0,6,5,4,3,7,8,9],short:=[]},{target:=0,perm:=#[2,1,0,6,5,4,3,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[2,3,4,5,6,0,1,7,8,9],short:=[]},{target:=0,perm:=#[2,3,4,5,6,0,1,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,7]},{target:=0,perm:=#[],short:=[2,3,4,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_3 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,2,1,0,6,5,4,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,2,3,4,5,6,0,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,9]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,2,3,4,5,6,0,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[2,3,4,5,6,0,1,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[2,3,4,5,6,0,1,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[3,2,1,0,6,5,4,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[3,2,1,0,6,5,4,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[2,3,4,5,6,0,1,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,7]},{target:=3,perm:=#[2,3,4,5,6,0,1,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,3,4,5,6,0,1,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[2,3,4,5,6,0,1,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_4 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,2,3,4,5,6,0,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[2,3,4,5,6,0,1,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[2,3,4,5,6,0,1,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,4,3,2,1,0,6,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_5 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,9]},{target:=0,perm:=#[],short:=[0,6,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[1,2,3,4,5,6,0,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,3,4,5,6,0,1,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,7]},{target:=4,perm:=#[5,4,3,2,1,0,6,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[5,6,0,1,2,3,4,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_6 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,7,9]},{target:=4,perm:=#[6,0,1,2,3,4,5,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,1,0,6,5,4,3,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[2,3,4,5,6,0,1,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,7]},{target:=0,perm:=#[],short:=[4,5,6,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[5,6,0,1,2,3,4,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2 : Array (Array Route) := #[t3_2_0,t3_2_1,t3_2_2,t3_2_3,t3_2_4,t3_2_5,t3_2_6]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_0 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,9]},{target:=4,perm:=#[0,1,2,3,4,5,6,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,2,1,0,6,5,4,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[3,4,5,6,0,1,2,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,7]},{target:=0,perm:=#[],short:=[0,6,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[0,6,5,4,3,2,1,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_1 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,1,2,3,4,5,6,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,2,3,4,5,6,0,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,2,3,4,5,6,0,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,3,2,1,0,6,5,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,9,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_2 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,9]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,2,1,0,6,5,4,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,2,3,4,5,6,0,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,9]},{target:=3,perm:=#[1,2,3,4,5,6,0,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[2,3,4,5,6,0,1,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[2,3,4,5,6,0,1,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[3,2,1,0,6,5,4,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[3,2,1,0,6,5,4,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[2,3,4,5,6,0,1,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,8]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[2,3,4,5,6,0,1,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,3,4,5,6,0,1,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[2,3,4,5,6,0,1,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_3 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,9]},{target:=0,perm:=#[],short:=[1,2,3,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[3,2,1,0,6,5,4,7,8,9],short:=[]},{target:=0,perm:=#[3,2,1,0,6,5,4,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[3,4,5,6,0,1,2,7,8,9],short:=[]},{target:=0,perm:=#[3,4,5,6,0,1,2,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,7]},{target:=0,perm:=#[],short:=[3,4,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_4 : Array Route := #[{target:=5,perm:=#[3,4,5,6,0,1,2,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,3,2,1,0,6,5,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[2,3,4,5,6,0,1,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,9]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[2,3,4,5,6,0,1,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[3,4,5,6,0,1,2,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[3,4,5,6,0,1,2,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[4,3,2,1,0,6,5,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[4,3,2,1,0,6,5,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[3,4,5,6,0,1,2,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,7]},{target:=3,perm:=#[3,4,5,6,0,1,2,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,4,5,6,0,1,2,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_5 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,3,4,5,6,0,1,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[3,4,5,6,0,1,2,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[3,4,5,6,0,1,2,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]},{target:=0,perm:=#[],short:=[3,4,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,5,4,3,2,1,0,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_6 : Array Route := #[{target:=5,perm:=#[0,6,5,4,3,2,1,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,7,9]},{target:=0,perm:=#[],short:=[0,1,9,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[2,3,4,5,6,0,1,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,4,5,6,0,1,2,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,7]},{target:=4,perm:=#[6,5,4,3,2,1,0,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3 : Array (Array Route) := #[t3_3_0,t3_3_1,t3_3_2,t3_3_3,t3_3_4,t3_3_5,t3_3_6]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_0 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[0,1,2,3,4,5,6,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,9]},{target:=0,perm:=#[],short:=[0,1,2,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[3,4,5,6,0,1,2,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,5,6,0,1,2,3,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,7]},{target:=4,perm:=#[0,6,5,4,3,2,1,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_1 : Array Route := #[{target:=5,perm:=#[0,1,2,3,4,5,6,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,9]},{target:=4,perm:=#[1,2,3,4,5,6,0,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,3,2,1,0,6,5,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[4,5,6,0,1,2,3,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,7]},{target:=0,perm:=#[],short:=[0,1,8,9,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_2 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,2,3,4,5,6,0,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[2,3,4,5,6,0,1,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[2,3,4,5,6,0,1,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,4,3,2,1,0,6,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_3 : Array Route := #[{target:=5,perm:=#[3,4,5,6,0,1,2,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,9]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,3,2,1,0,6,5,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[2,3,4,5,6,0,1,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,9]},{target:=3,perm:=#[2,3,4,5,6,0,1,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[3,4,5,6,0,1,2,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[3,4,5,6,0,1,2,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[4,3,2,1,0,6,5,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[4,3,2,1,0,6,5,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[3,4,5,6,0,1,2,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[3,4,5,6,0,1,2,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,4,5,6,0,1,2,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_4 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,9]},{target:=0,perm:=#[],short:=[2,3,4,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[4,3,2,1,0,6,5,7,8,9],short:=[]},{target:=0,perm:=#[4,3,2,1,0,6,5,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[4,5,6,0,1,2,3,7,8,9],short:=[]},{target:=0,perm:=#[4,5,6,0,1,2,3,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,7]},{target:=0,perm:=#[],short:=[4,5,6,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_5 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,5,6,0,1,2,3,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[4,5,6,0,1,2,3,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,4,3,2,1,0,6,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[3,4,5,6,0,1,2,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[3,4,5,6,0,1,2,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[4,5,6,0,1,2,3,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[4,5,6,0,1,2,3,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[5,4,3,2,1,0,6,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[5,4,3,2,1,0,6,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[4,5,6,0,1,2,3,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,7]},{target:=3,perm:=#[4,5,6,0,1,2,3,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_6 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,6,5,4,3,2,1,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,4,5,6,0,1,2,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[4,5,6,0,1,2,3,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[4,5,6,0,1,2,3,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,7]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4 : Array (Array Route) := #[t3_4_0,t3_4_1,t3_4_2,t3_4_3,t3_4_4,t3_4_5,t3_4_6]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_0 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[1,0,6,5,4,3,2,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,5,6,0,1,2,3,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,6,5,4,3,2,1,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,6,5,4,3,2,1,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[0,6,5,7,8]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_1 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,9]},{target:=4,perm:=#[1,0,6,5,4,3,2,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[1,2,3,4,5,6,0,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,9]},{target:=0,perm:=#[],short:=[1,2,3,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[4,5,6,0,1,2,3,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,6,0,1,2,3,4,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,9,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_2 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,9]},{target:=0,perm:=#[],short:=[0,1,2,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[1,2,3,4,5,6,0,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,9]},{target:=4,perm:=#[2,3,4,5,6,0,1,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,4,3,2,1,0,6,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[5,6,0,1,2,3,4,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_3 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,3,4,5,6,0,1,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[3,4,5,6,0,1,2,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[3,4,5,6,0,1,2,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,5,4,3,2,1,0,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_4 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[4,5,6,0,1,2,3,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[4,5,6,0,1,2,3,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,9]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,4,3,2,1,0,6,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[3,4,5,6,0,1,2,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,9]},{target:=3,perm:=#[3,4,5,6,0,1,2,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[4,5,6,0,1,2,3,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[4,5,6,0,1,2,3,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[5,4,3,2,1,0,6,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[5,4,3,2,1,0,6,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[4,5,6,0,1,2,3,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,8]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[4,5,6,0,1,2,3,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,8]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_5 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,9]},{target:=0,perm:=#[],short:=[0,6,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,9]},{target:=0,perm:=#[],short:=[3,4,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[5,4,3,2,1,0,6,7,8,9],short:=[]},{target:=0,perm:=#[5,4,3,2,1,0,6,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[5,6,0,1,2,3,4,7,8,9],short:=[]},{target:=0,perm:=#[5,6,0,1,2,3,4,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_6 : Array Route := #[{target:=2,perm:=#[0,6,5,4,3,2,1,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,7,9]},{target:=3,perm:=#[0,6,5,4,3,2,1,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,8,6]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,6,0,1,2,3,4,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[5,6,0,1,2,3,4,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,5,4,3,2,1,0,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[4,5,6,0,1,2,3,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,9]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[4,5,6,0,1,2,3,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[5,6,0,1,2,3,4,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[5,6,0,1,2,3,4,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[6,5,4,3,2,1,0,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[6,5,4,3,2,1,0,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5 : Array (Array Route) := #[t3_5_0,t3_5_1,t3_5_2,t3_5_3,t3_5_4,t3_5_5,t3_5_6]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_0 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,6,5,4,3,2,1,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,6,5,4,3,2,1,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,0,6,5,4,3,2,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,7,6]},{target:=3,perm:=#[1,0,6,5,4,3,2,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,8]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,0,1,2,3,4,5,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[0,6,5,4,3,2,1,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,6,5,4,3,2,1,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[0,6,5,4,3,2,1,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,6,5,4,3,2,1,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[6,0,1,2,3,4,5,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[6,0,1,2,3,4,5,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_1 : Array Route := #[{target:=2,perm:=#[1,0,6,5,4,3,2,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[1,0,6,5,4,3,2,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[2,1,0,6,5,4,3,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,6,0,1,2,3,4,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,9,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,8,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_2 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,0,1,2,3,4,5,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,7,6]},{target:=4,perm:=#[2,1,0,6,5,4,3,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[2,3,4,5,6,0,1,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,9]},{target:=0,perm:=#[],short:=[2,3,4,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[5,6,0,1,2,3,4,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_3 : Array Route := #[{target:=5,perm:=#[0,6,5,4,3,2,1,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,7,6]},{target:=0,perm:=#[],short:=[1,2,3,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[2,3,4,5,6,0,1,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,9]},{target:=4,perm:=#[3,4,5,6,0,1,2,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,5,4,3,2,1,0,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_4 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[0,6,5,4,3,2,1,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[3,4,5,6,0,1,2,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[4,5,6,0,1,2,3,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[4,5,6,0,1,2,3,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_5 : Array Route := #[{target:=2,perm:=#[0,6,5,4,3,2,1,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=3,perm:=#[0,6,5,4,3,2,1,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[0,6,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,7,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[5,6,0,1,2,3,4,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=5,perm:=#[5,6,0,1,2,3,4,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,8,9]},{target:=0,perm:=#[],short:=[]},{target:=4,perm:=#[6,5,4,3,2,1,0,7,8,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[4,5,6,0,1,2,3,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,9]},{target:=3,perm:=#[4,5,6,0,1,2,3,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[5,6,0,1,2,3,4,9,8,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[5,6,0,1,2,3,4,8,9,7],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[6,5,4,3,2,1,0,9,7,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[6,5,4,3,2,1,0,7,9,8],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_6 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[6,0,1,2,3,4,5,7,8,9],short:=[]},{target:=0,perm:=#[6,0,1,2,3,4,5,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,7,6]},{target:=0,perm:=#[],short:=[0,1,9,8,6]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,9]},{target:=0,perm:=#[],short:=[4,5,6,8,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[6,5,4,3,2,1,0,7,8,9],short:=[]},{target:=0,perm:=#[6,5,4,3,2,1,0,8,7,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6 : Array (Array Route) := #[t3_6_0,t3_6_1,t3_6_2,t3_6_3,t3_6_4,t3_6_5,t3_6_6]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3 : Array (Array (Array Route)) := #[t3_0,t3_1,t3_2,t3_3,t3_4,t3_5,t3_6]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def oneRoute(i:Fin 15):Route:=t1[i.val]?.getD default
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def twoRoute(i j:Fin 15)(b:Bool):Route:=(t2[i.val]?.getD #[])[2*j.val+(if b then 1 else 0)]?.getD default
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def threeRoute(i j k:Fin 7)(x y z:Bool):Route:=((t3[i.val]?.getD #[])[j.val]?.getD #[])[8*k.val+4*(if x then 1 else 0)+2*(if y then 1 else 0)+(if z then 1 else 0)]?.getD default
end OddOrbit729
end

/- Module OddOrbit729_dCheck0 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dCheck0 : ∀p : Fin 15, D ⟨(p.val+0),by omega⟩=diag cert (external 15 M ⟨(p.val+0),by omega⟩) := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_kCheck0 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck0 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+0),by omega⟩ j b=value cert (external 15 M ⟨(p.val+0),by omega⟩) (external 15 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck1 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+1),by omega⟩ j b=value cert (external 15 M ⟨(p.val+1),by omega⟩) (external 15 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck2 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+2),by omega⟩ j b=value cert (external 15 M ⟨(p.val+2),by omega⟩) (external 15 M j) b := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_kCheck1 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck3 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+3),by omega⟩ j b=value cert (external 15 M ⟨(p.val+3),by omega⟩) (external 15 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck4 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+4),by omega⟩ j b=value cert (external 15 M ⟨(p.val+4),by omega⟩) (external 15 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck5 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+5),by omega⟩ j b=value cert (external 15 M ⟨(p.val+5),by omega⟩) (external 15 M j) b := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_kCheck2 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck6 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+6),by omega⟩ j b=value cert (external 15 M ⟨(p.val+6),by omega⟩) (external 15 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck7 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+7),by omega⟩ j b=value cert (external 15 M ⟨(p.val+7),by omega⟩) (external 15 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck8 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+8),by omega⟩ j b=value cert (external 15 M ⟨(p.val+8),by omega⟩) (external 15 M j) b := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_kCheck3 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck9 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+9),by omega⟩ j b=value cert (external 15 M ⟨(p.val+9),by omega⟩) (external 15 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck10 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+10),by omega⟩ j b=value cert (external 15 M ⟨(p.val+10),by omega⟩) (external 15 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck11 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+11),by omega⟩ j b=value cert (external 15 M ⟨(p.val+11),by omega⟩) (external 15 M j) b := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_kCheck4 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck12 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+12),by omega⟩ j b=value cert (external 15 M ⟨(p.val+12),by omega⟩) (external 15 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck13 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+13),by omega⟩ j b=value cert (external 15 M ⟨(p.val+13),by omega⟩) (external 15 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck14 : ∀p : Fin 1, ∀j:Fin 15,∀b:Bool,K ⟨(p.val+14),by omega⟩ j b=value cert (external 15 M ⟨(p.val+14),by omega⟩) (external 15 M j) b := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_oneCheck0 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem oneCheck0 : ∀p : Fin 15, let i:Fin 15:=⟨(p.val+0),by omega⟩;D i<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (oneCS (external 15 M i)) oneEd) targets1 (oneRoute i) := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_twoCheck0 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck0 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+0),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck1 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+1),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_twoCheck1 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck2 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+2),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck3 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+3),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_twoCheck2 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck4 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+4),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck5 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+5),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_twoCheck3 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck6 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+6),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck7 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+7),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_twoCheck4 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck8 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+8),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck9 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+9),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_twoCheck5 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck10 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+10),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck11 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+11),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_twoCheck6 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck12 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+12),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck13 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+13),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_twoCheck7 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck14 : ∀p : Fin 1, let i:Fin 15:=⟨(p.val+14),by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_threeCheck0 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_0 : ∀k:Fin 7,∀x y z:Bool,D (singSite 0)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 0) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 0)) (external 15 M (singSite 0)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_1 : ∀k:Fin 7,∀x y z:Bool,D (singSite 0)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 0) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 0)) (external 15 M (singSite 1)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_2 : ∀k:Fin 7,∀x y z:Bool,D (singSite 0)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 0) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 0)) (external 15 M (singSite 2)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_3 : ∀k:Fin 7,∀x y z:Bool,D (singSite 0)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 0) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 0)) (external 15 M (singSite 3)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_4 : ∀k:Fin 7,∀x y z:Bool,D (singSite 0)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 0) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 0)) (external 15 M (singSite 4)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 4 k x y z):=by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_threeCheck1 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_5 : ∀k:Fin 7,∀x y z:Bool,D (singSite 0)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 0) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 0)) (external 15 M (singSite 5)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_6 : ∀k:Fin 7,∀x y z:Bool,D (singSite 0)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 0) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 0)) (external 15 M (singSite 6)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_0 : ∀k:Fin 7,∀x y z:Bool,D (singSite 1)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 1) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 1)) (external 15 M (singSite 0)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_1 : ∀k:Fin 7,∀x y z:Bool,D (singSite 1)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 1) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 1)) (external 15 M (singSite 1)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_2 : ∀k:Fin 7,∀x y z:Bool,D (singSite 1)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 1) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 1)) (external 15 M (singSite 2)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 2 k x y z):=by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_threeCheck2 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_3 : ∀k:Fin 7,∀x y z:Bool,D (singSite 1)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 1) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 1)) (external 15 M (singSite 3)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_4 : ∀k:Fin 7,∀x y z:Bool,D (singSite 1)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 1) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 1)) (external 15 M (singSite 4)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_5 : ∀k:Fin 7,∀x y z:Bool,D (singSite 1)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 1) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 1)) (external 15 M (singSite 5)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_6 : ∀k:Fin 7,∀x y z:Bool,D (singSite 1)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 1) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 1)) (external 15 M (singSite 6)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_0 : ∀k:Fin 7,∀x y z:Bool,D (singSite 2)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 2) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 2)) (external 15 M (singSite 0)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 0 k x y z):=by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_threeCheck3 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_1 : ∀k:Fin 7,∀x y z:Bool,D (singSite 2)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 2) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 2)) (external 15 M (singSite 1)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_2 : ∀k:Fin 7,∀x y z:Bool,D (singSite 2)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 2) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 2)) (external 15 M (singSite 2)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_3 : ∀k:Fin 7,∀x y z:Bool,D (singSite 2)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 2) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 2)) (external 15 M (singSite 3)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_4 : ∀k:Fin 7,∀x y z:Bool,D (singSite 2)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 2) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 2)) (external 15 M (singSite 4)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_5 : ∀k:Fin 7,∀x y z:Bool,D (singSite 2)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 2) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 2)) (external 15 M (singSite 5)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 5 k x y z):=by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_threeCheck4 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_6 : ∀k:Fin 7,∀x y z:Bool,D (singSite 2)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 2) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 2)) (external 15 M (singSite 6)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_0 : ∀k:Fin 7,∀x y z:Bool,D (singSite 3)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 3) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 3)) (external 15 M (singSite 0)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_1 : ∀k:Fin 7,∀x y z:Bool,D (singSite 3)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 3) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 3)) (external 15 M (singSite 1)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_2 : ∀k:Fin 7,∀x y z:Bool,D (singSite 3)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 3) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 3)) (external 15 M (singSite 2)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_3 : ∀k:Fin 7,∀x y z:Bool,D (singSite 3)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 3) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 3)) (external 15 M (singSite 3)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 3 k x y z):=by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_threeCheck5 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_4 : ∀k:Fin 7,∀x y z:Bool,D (singSite 3)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 3) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 3)) (external 15 M (singSite 4)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_5 : ∀k:Fin 7,∀x y z:Bool,D (singSite 3)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 3) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 3)) (external 15 M (singSite 5)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_6 : ∀k:Fin 7,∀x y z:Bool,D (singSite 3)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 3) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 3)) (external 15 M (singSite 6)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_0 : ∀k:Fin 7,∀x y z:Bool,D (singSite 4)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 4) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 4)) (external 15 M (singSite 0)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_1 : ∀k:Fin 7,∀x y z:Bool,D (singSite 4)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 4) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 4)) (external 15 M (singSite 1)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 1 k x y z):=by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_threeCheck6 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_2 : ∀k:Fin 7,∀x y z:Bool,D (singSite 4)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 4) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 4)) (external 15 M (singSite 2)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_3 : ∀k:Fin 7,∀x y z:Bool,D (singSite 4)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 4) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 4)) (external 15 M (singSite 3)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_4 : ∀k:Fin 7,∀x y z:Bool,D (singSite 4)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 4) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 4)) (external 15 M (singSite 4)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_5 : ∀k:Fin 7,∀x y z:Bool,D (singSite 4)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 4) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 4)) (external 15 M (singSite 5)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_6 : ∀k:Fin 7,∀x y z:Bool,D (singSite 4)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 4) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 4)) (external 15 M (singSite 6)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 6 k x y z):=by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_threeCheck7 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_0 : ∀k:Fin 7,∀x y z:Bool,D (singSite 5)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 5) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 5)) (external 15 M (singSite 0)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_1 : ∀k:Fin 7,∀x y z:Bool,D (singSite 5)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 5) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 5)) (external 15 M (singSite 1)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_2 : ∀k:Fin 7,∀x y z:Bool,D (singSite 5)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 5) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 5)) (external 15 M (singSite 2)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_3 : ∀k:Fin 7,∀x y z:Bool,D (singSite 5)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 5) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 5)) (external 15 M (singSite 3)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_4 : ∀k:Fin 7,∀x y z:Bool,D (singSite 5)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 5) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 5)) (external 15 M (singSite 4)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 4 k x y z):=by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_threeCheck8 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_5 : ∀k:Fin 7,∀x y z:Bool,D (singSite 5)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 5) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 5)) (external 15 M (singSite 5)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_6 : ∀k:Fin 7,∀x y z:Bool,D (singSite 5)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 5) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 5)) (external 15 M (singSite 6)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_0 : ∀k:Fin 7,∀x y z:Bool,D (singSite 6)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 6) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 6)) (external 15 M (singSite 0)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_1 : ∀k:Fin 7,∀x y z:Bool,D (singSite 6)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 6) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 6)) (external 15 M (singSite 1)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_2 : ∀k:Fin 7,∀x y z:Bool,D (singSite 6)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 6) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 6)) (external 15 M (singSite 2)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 2 k x y z):=by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729_threeCheck9 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_3 : ∀k:Fin 7,∀x y z:Bool,D (singSite 6)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 6) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 6)) (external 15 M (singSite 3)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_4 : ∀k:Fin 7,∀x y z:Bool,D (singSite 6)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 6) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 6)) (external 15 M (singSite 4)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_5 : ∀k:Fin 7,∀x y z:Bool,D (singSite 6)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 6) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 6)) (external 15 M (singSite 5)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_6 : ∀k:Fin 7,∀x y z:Bool,D (singSite 6)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 6) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 6)) (external 15 M (singSite 6)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 6 k x y z):=by decide +kernel
end OddOrbit729
end

/- Module OddOrbit729 -/
section
namespace OddOrbit729
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dCheck : ∀p : Fin 15, D ⟨p.val,by omega⟩=diag cert (external 15 M ⟨p.val,by omega⟩) := by
 intro p
 exact dCheck0 p
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck : ∀p : Fin 15, ∀j:Fin 15,∀b:Bool,K ⟨p.val,by omega⟩ j b=value cert (external 15 M ⟨p.val,by omega⟩) (external 15 M j) b := by
 intro p
 by_cases h0 : p.val < 1
 · have z := kCheck0 ⟨p.val-0,by omega⟩
   have eq : p.val-0+0=p.val := by omega
   simpa only[eq] using z
 by_cases h1 : p.val < 2
 · have z := kCheck1 ⟨p.val-1,by omega⟩
   have eq : p.val-1+1=p.val := by omega
   simpa only[eq] using z
 by_cases h2 : p.val < 3
 · have z := kCheck2 ⟨p.val-2,by omega⟩
   have eq : p.val-2+2=p.val := by omega
   simpa only[eq] using z
 by_cases h3 : p.val < 4
 · have z := kCheck3 ⟨p.val-3,by omega⟩
   have eq : p.val-3+3=p.val := by omega
   simpa only[eq] using z
 by_cases h4 : p.val < 5
 · have z := kCheck4 ⟨p.val-4,by omega⟩
   have eq : p.val-4+4=p.val := by omega
   simpa only[eq] using z
 by_cases h5 : p.val < 6
 · have z := kCheck5 ⟨p.val-5,by omega⟩
   have eq : p.val-5+5=p.val := by omega
   simpa only[eq] using z
 by_cases h6 : p.val < 7
 · have z := kCheck6 ⟨p.val-6,by omega⟩
   have eq : p.val-6+6=p.val := by omega
   simpa only[eq] using z
 by_cases h7 : p.val < 8
 · have z := kCheck7 ⟨p.val-7,by omega⟩
   have eq : p.val-7+7=p.val := by omega
   simpa only[eq] using z
 by_cases h8 : p.val < 9
 · have z := kCheck8 ⟨p.val-8,by omega⟩
   have eq : p.val-8+8=p.val := by omega
   simpa only[eq] using z
 by_cases h9 : p.val < 10
 · have z := kCheck9 ⟨p.val-9,by omega⟩
   have eq : p.val-9+9=p.val := by omega
   simpa only[eq] using z
 by_cases h10 : p.val < 11
 · have z := kCheck10 ⟨p.val-10,by omega⟩
   have eq : p.val-10+10=p.val := by omega
   simpa only[eq] using z
 by_cases h11 : p.val < 12
 · have z := kCheck11 ⟨p.val-11,by omega⟩
   have eq : p.val-11+11=p.val := by omega
   simpa only[eq] using z
 by_cases h12 : p.val < 13
 · have z := kCheck12 ⟨p.val-12,by omega⟩
   have eq : p.val-12+12=p.val := by omega
   simpa only[eq] using z
 by_cases h13 : p.val < 14
 · have z := kCheck13 ⟨p.val-13,by omega⟩
   have eq : p.val-13+13=p.val := by omega
   simpa only[eq] using z
 have z := kCheck14 ⟨p.val-14,by omega⟩
 have eq : p.val-14+14=p.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dRange : ∀i:Fin 15,D i= -1∨D i=0∨D i=1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem parity : ∀i j:Fin 15,∀b:Bool,D i=1→D j=1→K i j b%2=1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sing : ∀i:Fin 15,D i=1→∃j:Fin 7,i=singSite j:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem oneCheck : ∀p : Fin 15, let i:Fin 15:=⟨p.val,by omega⟩;D i<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (oneCS (external 15 M i)) oneEd) targets1 (oneRoute i) := by
 intro p
 exact oneCheck0 p
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck : ∀p : Fin 15, let i:Fin 15:=⟨p.val,by omega⟩;∀j:Fin 15,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 7 (sourceN (raw 7 A) (pairCS (external 15 M i) (external 15 M j)) (pairEd b)) targets2 (twoRoute i j b) := by
 intro p
 by_cases h0 : p.val < 1
 · have z := twoCheck0 ⟨p.val-0,by omega⟩
   have eq : p.val-0+0=p.val := by omega
   simpa only[eq] using z
 by_cases h1 : p.val < 2
 · have z := twoCheck1 ⟨p.val-1,by omega⟩
   have eq : p.val-1+1=p.val := by omega
   simpa only[eq] using z
 by_cases h2 : p.val < 3
 · have z := twoCheck2 ⟨p.val-2,by omega⟩
   have eq : p.val-2+2=p.val := by omega
   simpa only[eq] using z
 by_cases h3 : p.val < 4
 · have z := twoCheck3 ⟨p.val-3,by omega⟩
   have eq : p.val-3+3=p.val := by omega
   simpa only[eq] using z
 by_cases h4 : p.val < 5
 · have z := twoCheck4 ⟨p.val-4,by omega⟩
   have eq : p.val-4+4=p.val := by omega
   simpa only[eq] using z
 by_cases h5 : p.val < 6
 · have z := twoCheck5 ⟨p.val-5,by omega⟩
   have eq : p.val-5+5=p.val := by omega
   simpa only[eq] using z
 by_cases h6 : p.val < 7
 · have z := twoCheck6 ⟨p.val-6,by omega⟩
   have eq : p.val-6+6=p.val := by omega
   simpa only[eq] using z
 by_cases h7 : p.val < 8
 · have z := twoCheck7 ⟨p.val-7,by omega⟩
   have eq : p.val-7+7=p.val := by omega
   simpa only[eq] using z
 by_cases h8 : p.val < 9
 · have z := twoCheck8 ⟨p.val-8,by omega⟩
   have eq : p.val-8+8=p.val := by omega
   simpa only[eq] using z
 by_cases h9 : p.val < 10
 · have z := twoCheck9 ⟨p.val-9,by omega⟩
   have eq : p.val-9+9=p.val := by omega
   simpa only[eq] using z
 by_cases h10 : p.val < 11
 · have z := twoCheck10 ⟨p.val-10,by omega⟩
   have eq : p.val-10+10=p.val := by omega
   simpa only[eq] using z
 by_cases h11 : p.val < 12
 · have z := twoCheck11 ⟨p.val-11,by omega⟩
   have eq : p.val-11+11=p.val := by omega
   simpa only[eq] using z
 by_cases h12 : p.val < 13
 · have z := twoCheck12 ⟨p.val-12,by omega⟩
   have eq : p.val-12+12=p.val := by omega
   simpa only[eq] using z
 by_cases h13 : p.val < 14
 · have z := twoCheck13 ⟨p.val-13,by omega⟩
   have eq : p.val-13+13=p.val := by omega
   simpa only[eq] using z
 have z := twoCheck14 ⟨p.val-14,by omega⟩
 have eq : p.val-14+14=p.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0:∀j:Fin 7,∀k:Fin 7,∀x y z:Bool,D (singSite 0)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 0) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 0)) (external 15 M (singSite j)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_0_0
 · exact threeCheck_0_1
 · exact threeCheck_0_2
 · exact threeCheck_0_3
 · exact threeCheck_0_4
 · exact threeCheck_0_5
 · exact threeCheck_0_6
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1:∀j:Fin 7,∀k:Fin 7,∀x y z:Bool,D (singSite 1)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 1) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 1)) (external 15 M (singSite j)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_1_0
 · exact threeCheck_1_1
 · exact threeCheck_1_2
 · exact threeCheck_1_3
 · exact threeCheck_1_4
 · exact threeCheck_1_5
 · exact threeCheck_1_6
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2:∀j:Fin 7,∀k:Fin 7,∀x y z:Bool,D (singSite 2)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 2) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 2)) (external 15 M (singSite j)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_2_0
 · exact threeCheck_2_1
 · exact threeCheck_2_2
 · exact threeCheck_2_3
 · exact threeCheck_2_4
 · exact threeCheck_2_5
 · exact threeCheck_2_6
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3:∀j:Fin 7,∀k:Fin 7,∀x y z:Bool,D (singSite 3)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 3) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 3)) (external 15 M (singSite j)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_3_0
 · exact threeCheck_3_1
 · exact threeCheck_3_2
 · exact threeCheck_3_3
 · exact threeCheck_3_4
 · exact threeCheck_3_5
 · exact threeCheck_3_6
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4:∀j:Fin 7,∀k:Fin 7,∀x y z:Bool,D (singSite 4)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 4) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 4)) (external 15 M (singSite j)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_4_0
 · exact threeCheck_4_1
 · exact threeCheck_4_2
 · exact threeCheck_4_3
 · exact threeCheck_4_4
 · exact threeCheck_4_5
 · exact threeCheck_4_6
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5:∀j:Fin 7,∀k:Fin 7,∀x y z:Bool,D (singSite 5)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 5) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 5)) (external 15 M (singSite j)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_5_0
 · exact threeCheck_5_1
 · exact threeCheck_5_2
 · exact threeCheck_5_3
 · exact threeCheck_5_4
 · exact threeCheck_5_5
 · exact threeCheck_5_6
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6:∀j:Fin 7,∀k:Fin 7,∀x y z:Bool,D (singSite 6)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 6) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite 6)) (external 15 M (singSite j)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_6_0
 · exact threeCheck_6_1
 · exact threeCheck_6_2
 · exact threeCheck_6_3
 · exact threeCheck_6_4
 · exact threeCheck_6_5
 · exact threeCheck_6_6
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck:∀i j:Fin 7,∀k:Fin 7,∀x y z:Bool,D (singSite i)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite i) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite i) (singSite k) z)^2≤1→K (singSite i) (singSite j) x*K (singSite j) (singSite k) y*K (singSite i) (singSite k) z<0→RouteOK (by omega) 7 (sourceN (raw 7 A) (threeCS (external 15 M (singSite i)) (external 15 M (singSite j)) (external 15 M (singSite k))) (threeEd x y z)) targets3 (threeRoute i j k x y z):=by
 intro i;fin_cases i
 · exact threeCheck_0
 · exact threeCheck_1
 · exact threeCheck_2
 · exact threeCheck_3
 · exact threeCheck_4
 · exact threeCheck_5
 · exact threeCheck_6
end OddOrbit729
end

/- Module OddCycleSolve729 -/
section
namespace OddCycleSolve729
open scoped Matrix
open SimpleGraph ErdosSparseInertia ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29 OddOrbit729
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem solve(e:Fin 7→V)(be:fits G e (raw 7 A))(minimal:∀k,OddLength G k → 7 ≤ k)
 (all1:∀i:Fin targets1.size,Occurs G (raw 8 (targets1[i.val]?.getD #[]))→IsC5 G)
 (all2:∀i:Fin targets2.size,Occurs G (raw 9 (targets2[i.val]?.getD #[]))→IsC5 G)
 (all3:∀i:Fin targets3.size,Occurs G (raw 10 (targets3[i.val]?.getD #[]))→IsC5 G):IsC5 G:=by
 classical
 let l(u:V):Fin 15:=Classical.choose (maskCover G e M bad be minimal maskCheck u)
 have le(u:V):external 15 M (l u)=number G e u:=Classical.choose_spec (maskCover G e M bad be minimal maskCheck u)
 have dd(u:V):D (l u)=intK G cert e u u:=by
  rw[dCheck,le,intDiag]
 have kk(u v:V):K (l u) (l v) (decide (G.Adj u v))=intK G cert e u v:=by
  rw[kCheck,le,le];rfl
 apply select G cert e
 · intro u;rw[←dd];exact dRange (l u)
 · intro u v du dv
   rw[←kk];exact parity (l u) (l v) _ (dd u ▸ du) (dd v ▸ dv)
 · intro u h
   have h':D (l u)<0:=by rwa[dd]
   have hh:=actualOne G e be u
   rw[←le]at hh
   exact routeOK G (by omega) hh minimal targets1 (oneRoute (l u)) (oneCheck (l u) h') all1
 · intro u v du dv ng
   have hh:=OddAnchorBase29.actualPair G e be u v
   rw[←le u,←le v]at hh
   have ddu:0 ≤ D (l u):=by rwa[dd]
   have ddv:0 ≤ D (l v):=by rwa[dd]
   have neg:D (l u)*D (l v)<(K (l u) (l v) (decide (G.Adj u v)))^2:=by rwa[dd,dd,kk]
   exact routeOK G (by omega) hh minimal targets2 (twoRoute (l u) (l v) _) (twoCheck (l u) (l v) _ ddu ddv neg) all2
 · intro u v w du dv dw uv vw uw ng
   have du':D (l u)=1:=by rwa[dd]
   have dv':D (l v)=1:=by rwa[dd]
   have dw':D (l w)=1:=by rwa[dd]
   obtain ⟨i,ei⟩:=sing (l u) du'
   obtain ⟨j,ej⟩:=sing (l v) dv'
   obtain ⟨k,ek⟩:=sing (l w) dw'
   have hh:=actualThree G e be u v w
   rw[←le u,←le v,←le w,ei,ej,ek]at hh
   have x:K (singSite i) (singSite j) (decide (G.Adj u v))=intK G cert e u v:=by rw[←ei,←ej,kk]
   have y:K (singSite j) (singSite k) (decide (G.Adj v w))=intK G cert e v w:=by rw[←ej,←ek,kk]
   have z:K (singSite i) (singSite k) (decide (G.Adj u w))=intK G cert e u w:=by rw[←ei,←ek,kk]
   have h:=threeCheck i j k (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj u w))
     (by rwa[←ei]) (by rwa[←ej]) (by rwa[←ek]) (by rwa[x]) (by rwa[y]) (by rwa[z]) (by rwa[x,y,z])
   exact routeOK G (by omega) hh minimal targets3 (threeRoute i j k _ _ _) h all3
 · intro ps
   exact OddAnchorPSD29.finishPSD G cert (by omega) e be minimal ps OddA7_029.M OddA7_029.zero OddA7_029.one OddA7_029.both OddA7_029.rows OddA7_029.bad
    (by decide +kernel) (by unfold Function.Injective;decide +kernel) OddA7_029.rowCheck OddA7_029.pairCheck
    (by decide +kernel) (by decide +kernel) (by decide +kernel) OddA7_029.roots OddA7_029.cn OddA7_029.cliqueCheck 0 (by decide +kernel) (by decide +kernel)
    OddA7_029.trees OddA7_029.ix OddA7_029.treeCheck OddA7_029.rootCheck
end OddCycleSolve729
end

/- Module OddMask929 -/
section
namespace OddMask929
open OddSelect29 ErdosSeedContact ErdosSaturatedGram29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev A := OddA9_029.A
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def M : Array ℕ := #[0,1,2,4,8,16,32,64,128,256,258,5,10,20,40,80,160,320,129]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bad : Array (List ℕ) := #[[],[],[],[0,1,9],[],[],[1,2,9],[0,1,9],[],[0,1,2,3,9],[],[0,1,2,3,9],[2,3,9],[0,1,2,3,9],[1,2,9],[0,1,2,3,9],[],[0,8,7,6,5,4,9],[1,2,3,4,9],[0,1,9],[],[0,8,7,6,5,4,9],[1,2,3,4,9],[0,1,9],[3,4,9],[0,1,2,3,9],[1,2,3,4,9],[0,1,2,3,9],[2,3,9],[0,1,2,3,9],[1,2,3,4,9],[0,1,2,3,9],[],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[3,4,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[],[0,8,7,6,9],[1,2,3,4,5,6,9],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[3,4,5,6,9],[0,1,2,3,9],[1,2,3,4,5,6,9],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[],[0,8,7,6,5,4,9],[1,2,3,4,5,6,9],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[3,4,5,6,9],[0,1,2,3,9],[1,2,3,4,5,6,9],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[5,6,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[3,4,5,6,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[4,5,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[3,4,5,6,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[],[],[0,1,9,7,8],[0,1,9],[2,3,4,5,6,7,9],[2,3,4,5,6,7,9],[0,1,9,7,8],[0,1,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[4,5,6,7,9],[0,8,7,6,5,4,9],[0,1,9,7,8],[0,1,9],[2,3,4,5,6,7,9],[0,8,7,6,5,4,9],[0,1,9,7,8],[0,1,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,6,7,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[4,5,6,7,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[2,3,4,5,6,7,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[6,7,9],[0,8,7,6,9],[0,1,9,7,8],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[4,5,6,7,9],[0,8,7,6,5,4,9],[0,1,9,7,8],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[5,6,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[4,5,6,7,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[],[0,8,9],[],[0,1,9],[0,1,2,9,8],[0,1,2,9,8],[0,1,2,9,8],[0,1,2,9,8],[3,4,5,6,7,8,9],[0,1,2,3,9],[3,4,5,6,7,8,9],[0,1,2,3,9],[0,1,2,9,8],[0,1,2,3,9],[0,1,2,9,8],[0,1,2,3,9],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[3,4,5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[],[0,8,7,6,9],[1,2,3,4,5,6,9],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[3,4,5,6,7,8,9],[0,1,2,3,9],[1,2,3,4,5,6,9],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[0,1,2,9,6,7,8],[0,1,2,3,9],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[3,4,5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[7,8,9],[0,8,9],[0,1,9,7,8],[0,1,9],[0,1,2,9,8],[0,1,2,9,8],[0,1,2,9,8],[0,1,2,9,8],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[0,1,2,9,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[6,7,9],[0,8,7,6,9],[0,1,9,7,8],[0,1,9],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,9,6,7,8],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,9,7,8],[0,1,2,3,9],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[0,1,2,3,4,9,8],[5,6,7,8,9],[0,1,2,3,4,5,9],[0,1,9,5,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,9,6,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,9,7,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9],[0,1,2,3,4,9,8],[0,1,2,3,4,5,9]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck0 : ∀p : Fin 64, MaskOK 9 9 19 A M bad ⟨(p.val+0),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck64 : ∀p : Fin 64, MaskOK 9 9 19 A M bad ⟨(p.val+64),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck128 : ∀p : Fin 64, MaskOK 9 9 19 A M bad ⟨(p.val+128),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck192 : ∀p : Fin 64, MaskOK 9 9 19 A M bad ⟨(p.val+192),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck256 : ∀p : Fin 64, MaskOK 9 9 19 A M bad ⟨(p.val+256),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck320 : ∀p : Fin 64, MaskOK 9 9 19 A M bad ⟨(p.val+320),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck384 : ∀p : Fin 64, MaskOK 9 9 19 A M bad ⟨(p.val+384),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck448 : ∀p : Fin 64, MaskOK 9 9 19 A M bad ⟨(p.val+448),by omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskCheck : ∀p : Fin 512, MaskOK 9 9 19 A M bad ⟨p.val,by omega⟩ := by
 intro p
 by_cases h0 : p.val < 64
 · have z := maskCheck0 ⟨p.val-0,by omega⟩
   have eq : p.val-0+0=p.val := by omega
   simpa only[eq] using z
 by_cases h64 : p.val < 128
 · have z := maskCheck64 ⟨p.val-64,by omega⟩
   have eq : p.val-64+64=p.val := by omega
   simpa only[eq] using z
 by_cases h128 : p.val < 192
 · have z := maskCheck128 ⟨p.val-128,by omega⟩
   have eq : p.val-128+128=p.val := by omega
   simpa only[eq] using z
 by_cases h192 : p.val < 256
 · have z := maskCheck192 ⟨p.val-192,by omega⟩
   have eq : p.val-192+192=p.val := by omega
   simpa only[eq] using z
 by_cases h256 : p.val < 320
 · have z := maskCheck256 ⟨p.val-256,by omega⟩
   have eq : p.val-256+256=p.val := by omega
   simpa only[eq] using z
 by_cases h320 : p.val < 384
 · have z := maskCheck320 ⟨p.val-320,by omega⟩
   have eq : p.val-320+320=p.val := by omega
   simpa only[eq] using z
 by_cases h384 : p.val < 448
 · have z := maskCheck384 ⟨p.val-384,by omega⟩
   have eq : p.val-384+384=p.val := by omega
   simpa only[eq] using z
 have z := maskCheck448 ⟨p.val-448,by omega⟩
 have eq : p.val-448+448=p.val := by omega
 simpa only[eq] using z
end OddMask929
end

/- Module OddOrbit929Data -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev A := OddA9_029.A
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev cert := OddA9_029.cert
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev M := OddMask929.M
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev bad := OddMask929.bad
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
abbrev maskCheck := OddMask929.maskCheck
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def dt : Array ℤ := #[0,-1,-1,-1,-1,-1,-1,-1,-1,-1,0,0,0,0,0,0,0,0,0]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def vt : Array (Array ℤ) := #[#[0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2],#[0,2,-1,1,-1,1,1,3,1,3,-1,1,-1,1,1,3,1,3,-1,1,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2],#[0,2,-1,1,-1,1,-1,1,1,3,1,3,-1,1,-1,1,1,3,1,3,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2],#[0,2,1,3,-1,1,-1,1,-1,1,1,3,1,3,-1,1,-1,1,1,3,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2],#[0,2,1,3,1,3,-1,1,-1,1,-1,1,1,3,1,3,-1,1,-1,1,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2],#[0,2,-1,1,1,3,1,3,-1,1,-1,1,-1,1,1,3,1,3,-1,1,0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2],#[0,2,-1,1,-1,1,1,3,1,3,-1,1,-1,1,-1,1,1,3,1,3,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2],#[0,2,1,3,-1,1,-1,1,1,3,1,3,-1,1,-1,1,-1,1,1,3,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,0,2],#[0,2,1,3,1,3,-1,1,-1,1,1,3,1,3,-1,1,-1,1,-1,1,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2],#[0,2,-1,1,1,3,1,3,-1,1,-1,1,1,3,1,3,-1,1,-1,1,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0],#[0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,-2,0],#[0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2],#[0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0,0,2,0,2,0,2,0,2,0,2],#[0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0,0,2,0,2,0,2,0,2],#[0,2,0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0,0,2,0,2,0,2],#[0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0,0,2,0,2],#[0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0,0,2],#[0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2,-2,0],#[0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,-2,0,0,2,0,2,0,2,0,2,0,2,0,2,-2,0,0,2]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def D(i:Fin 19):ℤ:=dt[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def K(i j:Fin 19)(b:Bool):ℤ:=(vt[i.val]?.getD #[])[2*j.val+(if b then 1 else 0)]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def singSite(i:Fin 9):Fin 19:=⟨i.val+1,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def targets1 : Array (Array ℕ) := #[#[770,5,10,20,40,80,160,320,129,1]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def targets2 : Array (Array ℕ) := #[#[258,5,10,20,40,80,160,320,129,1024,512],#[1282,5,1034,20,40,80,160,320,129,1024,517],#[770,1029,522,1044,40,80,160,320,129,5,10]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def targets3 : Array (Array ℕ) := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t1 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,8,7,6,5,4,3,2,1,9],short:=[]},{target:=0,perm:=#[1,0,8,7,6,5,4,3,2,9],short:=[]},{target:=0,perm:=#[2,1,0,8,7,6,5,4,3,9],short:=[]},{target:=0,perm:=#[3,2,1,0,8,7,6,5,4,9],short:=[]},{target:=0,perm:=#[4,3,2,1,0,8,7,6,5,9],short:=[]},{target:=0,perm:=#[5,4,3,2,1,0,8,7,6,9],short:=[]},{target:=0,perm:=#[6,5,4,3,2,1,0,8,7,9],short:=[]},{target:=0,perm:=#[7,6,5,4,3,2,1,0,8,9],short:=[]},{target:=0,perm:=#[8,7,6,5,4,3,2,1,0,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_0 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[0,8,7,6,5,4,3,2,1,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[1,0,8,7,6,5,4,3,2,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[0,1,2,3,4,5,6,7,8,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[1,2,3,4,5,6,7,8,0,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[2,3,4,5,6,7,8,0,1,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[3,4,5,6,7,8,0,1,2,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[4,5,6,7,8,0,1,2,3,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[5,6,7,8,0,1,2,3,4,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[6,7,8,0,1,2,3,4,5,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[0,8,7,6,5,4,3,2,1,9,10],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_1 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_2 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_3 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_4 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_5 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_6 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_7 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_8 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_9 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_10 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[1,0,8,7,6,5,4,3,2,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,10,8]},{target:=2,perm:=#[2,1,0,8,7,6,5,4,3,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,10,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8,9,10]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,10,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,10,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,4,5,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,10,6,7,8]},{target:=2,perm:=#[1,0,8,7,6,5,4,3,2,9,10],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_11 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[0,1,2,3,4,5,6,7,8,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[2,1,0,8,7,6,5,4,3,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,10]},{target:=2,perm:=#[0,1,2,3,4,5,6,7,8,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,4,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,8,7,6,5,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,4,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,10,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,5,6,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,10]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_12 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[1,2,3,4,5,6,7,8,0,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,9,10,8]},{target:=2,perm:=#[0,1,2,3,4,5,6,7,8,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,9,10]},{target:=2,perm:=#[1,2,3,4,5,6,7,8,0,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,4,5,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,9,10,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,4,5,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,9,10,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,6,7,10,9]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_13 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[2,3,4,5,6,7,8,0,1,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,4,9,10]},{target:=2,perm:=#[1,2,3,4,5,6,7,8,0,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,9,10]},{target:=2,perm:=#[2,3,4,5,6,7,8,0,1,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,5,6,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,9,10,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,5,6,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,4,9,10]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_14 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[3,4,5,6,7,8,0,1,2,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,9,10,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,8,7,6,5,9,10]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,4,5,9,10]},{target:=2,perm:=#[2,3,4,5,6,7,8,0,1,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,9,10]},{target:=2,perm:=#[3,4,5,6,7,8,0,1,2,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,6,7,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,9,10,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,8,7,6,5,9,10]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_15 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[4,5,6,7,8,0,1,2,3,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,10,9,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,4,9,10]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,10,9,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,5,6,9,10]},{target:=2,perm:=#[3,4,5,6,7,8,0,1,2,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,9,10]},{target:=2,perm:=#[4,5,6,7,8,0,1,2,3,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,4,9,10]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_16 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[5,6,7,8,0,1,2,3,4,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,4,5,9,10]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,10,9,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[1,2,3,4,5,9,10]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,10,9,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,6,7,9,10]},{target:=2,perm:=#[4,5,6,7,8,0,1,2,3,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[5,6,7,9,10]},{target:=2,perm:=#[5,6,7,8,0,1,2,3,4,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,8,7,6,5,9,10]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_17 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[6,7,8,0,1,2,3,4,5,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,10,9,6,7,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,5,6,9,10]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,10,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[2,3,4,5,6,9,10]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,10,9,8]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[4,5,6,7,8,9,10]},{target:=2,perm:=#[5,6,7,8,0,1,2,3,4,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[6,7,8,9,10]},{target:=2,perm:=#[0,8,7,6,5,4,3,2,1,10,9],short:=[]},{target:=0,perm:=#[],short:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2_18 : Array Route := #[{target:=0,perm:=#[],short:=[]},{target:=1,perm:=#[0,8,7,6,5,4,3,2,1,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=2,perm:=#[1,0,8,7,6,5,4,3,2,10,9],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[3,4,5,6,7,9,10]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,4,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,8,7,6,5,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,1,2,3,4,10,9]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,8,7,6,5,10,9]},{target:=2,perm:=#[0,8,7,6,5,4,3,2,1,9,10],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[]},{target:=0,perm:=#[],short:=[0,8,7,9,10]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t2 : Array (Array Route) := #[t2_0,t2_1,t2_2,t2_3,t2_4,t2_5,t2_6,t2_7,t2_8,t2_9,t2_10,t2_11,t2_12,t2_13,t2_14,t2_15,t2_16,t2_17,t2_18]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_0 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_1 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_2 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_3 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_4 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_5 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_6 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_7 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0_8 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_0 : Array (Array Route) := #[t3_0_0,t3_0_1,t3_0_2,t3_0_3,t3_0_4,t3_0_5,t3_0_6,t3_0_7,t3_0_8]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_0 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_1 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_2 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_3 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_4 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_5 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_6 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_7 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1_8 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_1 : Array (Array Route) := #[t3_1_0,t3_1_1,t3_1_2,t3_1_3,t3_1_4,t3_1_5,t3_1_6,t3_1_7,t3_1_8]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_0 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_1 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_2 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_3 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_4 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_5 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_6 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_7 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2_8 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_2 : Array (Array Route) := #[t3_2_0,t3_2_1,t3_2_2,t3_2_3,t3_2_4,t3_2_5,t3_2_6,t3_2_7,t3_2_8]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_0 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_1 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_2 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_3 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_4 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_5 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_6 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_7 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3_8 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_3 : Array (Array Route) := #[t3_3_0,t3_3_1,t3_3_2,t3_3_3,t3_3_4,t3_3_5,t3_3_6,t3_3_7,t3_3_8]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_0 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_1 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_2 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_3 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_4 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_5 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_6 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_7 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4_8 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_4 : Array (Array Route) := #[t3_4_0,t3_4_1,t3_4_2,t3_4_3,t3_4_4,t3_4_5,t3_4_6,t3_4_7,t3_4_8]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_0 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_1 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_2 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_3 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_4 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_5 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_6 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_7 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5_8 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_5 : Array (Array Route) := #[t3_5_0,t3_5_1,t3_5_2,t3_5_3,t3_5_4,t3_5_5,t3_5_6,t3_5_7,t3_5_8]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_0 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_1 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_2 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_3 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_4 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_5 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_6 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_7 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6_8 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_6 : Array (Array Route) := #[t3_6_0,t3_6_1,t3_6_2,t3_6_3,t3_6_4,t3_6_5,t3_6_6,t3_6_7,t3_6_8]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_7_0 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_7_1 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_7_2 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_7_3 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_7_4 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_7_5 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_7_6 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_7_7 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_7_8 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_7 : Array (Array Route) := #[t3_7_0,t3_7_1,t3_7_2,t3_7_3,t3_7_4,t3_7_5,t3_7_6,t3_7_7,t3_7_8]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_8_0 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_8_1 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_8_2 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_8_3 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_8_4 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_8_5 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_8_6 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_8_7 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_8_8 : Array Route := #[]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3_8 : Array (Array Route) := #[t3_8_0,t3_8_1,t3_8_2,t3_8_3,t3_8_4,t3_8_5,t3_8_6,t3_8_7,t3_8_8]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def t3 : Array (Array (Array Route)) := #[t3_0,t3_1,t3_2,t3_3,t3_4,t3_5,t3_6,t3_7,t3_8]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def oneRoute(i:Fin 19):Route:=t1[i.val]?.getD default
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def twoRoute(i j:Fin 19)(b:Bool):Route:=(t2[i.val]?.getD #[])[2*j.val+(if b then 1 else 0)]?.getD default
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def threeRoute(i j k:Fin 9)(x y z:Bool):Route:=((t3[i.val]?.getD #[])[j.val]?.getD #[])[8*k.val+4*(if x then 1 else 0)+2*(if y then 1 else 0)+(if z then 1 else 0)]?.getD default
end OddOrbit929
end

/- Module OddOrbit929_dCheck0 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dCheck0 : ∀p : Fin 19, D ⟨(p.val+0),by omega⟩=diag cert (external 19 M ⟨(p.val+0),by omega⟩) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_kCheck0 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck0 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+0),by omega⟩ j b=value cert (external 19 M ⟨(p.val+0),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck1 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+1),by omega⟩ j b=value cert (external 19 M ⟨(p.val+1),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck2 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+2),by omega⟩ j b=value cert (external 19 M ⟨(p.val+2),by omega⟩) (external 19 M j) b := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_kCheck1 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck3 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+3),by omega⟩ j b=value cert (external 19 M ⟨(p.val+3),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck4 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+4),by omega⟩ j b=value cert (external 19 M ⟨(p.val+4),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck5 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+5),by omega⟩ j b=value cert (external 19 M ⟨(p.val+5),by omega⟩) (external 19 M j) b := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_kCheck2 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck6 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+6),by omega⟩ j b=value cert (external 19 M ⟨(p.val+6),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck7 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+7),by omega⟩ j b=value cert (external 19 M ⟨(p.val+7),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck8 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+8),by omega⟩ j b=value cert (external 19 M ⟨(p.val+8),by omega⟩) (external 19 M j) b := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_kCheck3 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck9 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+9),by omega⟩ j b=value cert (external 19 M ⟨(p.val+9),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck10 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+10),by omega⟩ j b=value cert (external 19 M ⟨(p.val+10),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck11 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+11),by omega⟩ j b=value cert (external 19 M ⟨(p.val+11),by omega⟩) (external 19 M j) b := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_kCheck4 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck12 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+12),by omega⟩ j b=value cert (external 19 M ⟨(p.val+12),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck13 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+13),by omega⟩ j b=value cert (external 19 M ⟨(p.val+13),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck14 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+14),by omega⟩ j b=value cert (external 19 M ⟨(p.val+14),by omega⟩) (external 19 M j) b := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_kCheck5 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck15 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+15),by omega⟩ j b=value cert (external 19 M ⟨(p.val+15),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck16 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+16),by omega⟩ j b=value cert (external 19 M ⟨(p.val+16),by omega⟩) (external 19 M j) b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck17 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+17),by omega⟩ j b=value cert (external 19 M ⟨(p.val+17),by omega⟩) (external 19 M j) b := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_kCheck6 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck18 : ∀p : Fin 1, ∀j:Fin 19,∀b:Bool,K ⟨(p.val+18),by omega⟩ j b=value cert (external 19 M ⟨(p.val+18),by omega⟩) (external 19 M j) b := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_oneCheck0 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem oneCheck0 : ∀p : Fin 19, let i:Fin 19:=⟨(p.val+0),by omega⟩;D i<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (oneCS (external 19 M i)) oneEd) targets1 (oneRoute i) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_twoCheck0 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck0 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+0),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck1 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+1),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_twoCheck1 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck2 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+2),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck3 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+3),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_twoCheck2 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck4 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+4),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck5 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+5),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_twoCheck3 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck6 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+6),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck7 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+7),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_twoCheck4 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck8 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+8),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck9 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+9),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_twoCheck5 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck10 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+10),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck11 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+11),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_twoCheck6 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck12 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+12),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck13 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+13),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_twoCheck7 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck14 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+14),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck15 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+15),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_twoCheck8 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck16 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+16),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck17 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+17),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_twoCheck9 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck18 : ∀p : Fin 1, let i:Fin 19:=⟨(p.val+18),by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck0 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_0 : ∀k:Fin 9,∀x y z:Bool,D (singSite 0)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 0) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 0)) (external 19 M (singSite 0)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_1 : ∀k:Fin 9,∀x y z:Bool,D (singSite 0)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 0) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 0)) (external 19 M (singSite 1)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_2 : ∀k:Fin 9,∀x y z:Bool,D (singSite 0)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 0) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 0)) (external 19 M (singSite 2)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_3 : ∀k:Fin 9,∀x y z:Bool,D (singSite 0)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 0) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 0)) (external 19 M (singSite 3)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_4 : ∀k:Fin 9,∀x y z:Bool,D (singSite 0)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 0) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 0)) (external 19 M (singSite 4)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 4 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck1 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_5 : ∀k:Fin 9,∀x y z:Bool,D (singSite 0)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 0) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 0)) (external 19 M (singSite 5)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_6 : ∀k:Fin 9,∀x y z:Bool,D (singSite 0)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 0) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 0)) (external 19 M (singSite 6)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_7 : ∀k:Fin 9,∀x y z:Bool,D (singSite 0)=1→D (singSite 7)=1→D (singSite k)=1→(K (singSite 0) (singSite 7) x)^2≤1→(K (singSite 7) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 7) x*K (singSite 7) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 0)) (external 19 M (singSite 7)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 7 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0_8 : ∀k:Fin 9,∀x y z:Bool,D (singSite 0)=1→D (singSite 8)=1→D (singSite k)=1→(K (singSite 0) (singSite 8) x)^2≤1→(K (singSite 8) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite 8) x*K (singSite 8) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 0)) (external 19 M (singSite 8)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 8 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_0 : ∀k:Fin 9,∀x y z:Bool,D (singSite 1)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 1) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 1)) (external 19 M (singSite 0)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 0 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck2 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_1 : ∀k:Fin 9,∀x y z:Bool,D (singSite 1)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 1) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 1)) (external 19 M (singSite 1)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_2 : ∀k:Fin 9,∀x y z:Bool,D (singSite 1)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 1) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 1)) (external 19 M (singSite 2)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_3 : ∀k:Fin 9,∀x y z:Bool,D (singSite 1)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 1) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 1)) (external 19 M (singSite 3)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_4 : ∀k:Fin 9,∀x y z:Bool,D (singSite 1)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 1) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 1)) (external 19 M (singSite 4)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_5 : ∀k:Fin 9,∀x y z:Bool,D (singSite 1)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 1) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 1)) (external 19 M (singSite 5)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 5 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck3 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_6 : ∀k:Fin 9,∀x y z:Bool,D (singSite 1)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 1) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 1)) (external 19 M (singSite 6)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_7 : ∀k:Fin 9,∀x y z:Bool,D (singSite 1)=1→D (singSite 7)=1→D (singSite k)=1→(K (singSite 1) (singSite 7) x)^2≤1→(K (singSite 7) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 7) x*K (singSite 7) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 1)) (external 19 M (singSite 7)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 7 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1_8 : ∀k:Fin 9,∀x y z:Bool,D (singSite 1)=1→D (singSite 8)=1→D (singSite k)=1→(K (singSite 1) (singSite 8) x)^2≤1→(K (singSite 8) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite 8) x*K (singSite 8) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 1)) (external 19 M (singSite 8)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 8 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_0 : ∀k:Fin 9,∀x y z:Bool,D (singSite 2)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 2) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 2)) (external 19 M (singSite 0)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_1 : ∀k:Fin 9,∀x y z:Bool,D (singSite 2)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 2) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 2)) (external 19 M (singSite 1)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 1 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck4 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_2 : ∀k:Fin 9,∀x y z:Bool,D (singSite 2)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 2) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 2)) (external 19 M (singSite 2)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_3 : ∀k:Fin 9,∀x y z:Bool,D (singSite 2)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 2) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 2)) (external 19 M (singSite 3)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_4 : ∀k:Fin 9,∀x y z:Bool,D (singSite 2)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 2) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 2)) (external 19 M (singSite 4)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_5 : ∀k:Fin 9,∀x y z:Bool,D (singSite 2)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 2) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 2)) (external 19 M (singSite 5)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_6 : ∀k:Fin 9,∀x y z:Bool,D (singSite 2)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 2) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 2)) (external 19 M (singSite 6)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 6 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck5 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_7 : ∀k:Fin 9,∀x y z:Bool,D (singSite 2)=1→D (singSite 7)=1→D (singSite k)=1→(K (singSite 2) (singSite 7) x)^2≤1→(K (singSite 7) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 7) x*K (singSite 7) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 2)) (external 19 M (singSite 7)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 7 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2_8 : ∀k:Fin 9,∀x y z:Bool,D (singSite 2)=1→D (singSite 8)=1→D (singSite k)=1→(K (singSite 2) (singSite 8) x)^2≤1→(K (singSite 8) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite 8) x*K (singSite 8) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 2)) (external 19 M (singSite 8)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 8 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_0 : ∀k:Fin 9,∀x y z:Bool,D (singSite 3)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 3) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 3)) (external 19 M (singSite 0)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_1 : ∀k:Fin 9,∀x y z:Bool,D (singSite 3)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 3) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 3)) (external 19 M (singSite 1)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_2 : ∀k:Fin 9,∀x y z:Bool,D (singSite 3)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 3) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 3)) (external 19 M (singSite 2)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 2 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck6 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_3 : ∀k:Fin 9,∀x y z:Bool,D (singSite 3)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 3) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 3)) (external 19 M (singSite 3)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_4 : ∀k:Fin 9,∀x y z:Bool,D (singSite 3)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 3) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 3)) (external 19 M (singSite 4)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_5 : ∀k:Fin 9,∀x y z:Bool,D (singSite 3)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 3) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 3)) (external 19 M (singSite 5)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_6 : ∀k:Fin 9,∀x y z:Bool,D (singSite 3)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 3) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 3)) (external 19 M (singSite 6)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_7 : ∀k:Fin 9,∀x y z:Bool,D (singSite 3)=1→D (singSite 7)=1→D (singSite k)=1→(K (singSite 3) (singSite 7) x)^2≤1→(K (singSite 7) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 7) x*K (singSite 7) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 3)) (external 19 M (singSite 7)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 7 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck7 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3_8 : ∀k:Fin 9,∀x y z:Bool,D (singSite 3)=1→D (singSite 8)=1→D (singSite k)=1→(K (singSite 3) (singSite 8) x)^2≤1→(K (singSite 8) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite 8) x*K (singSite 8) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 3)) (external 19 M (singSite 8)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 8 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_0 : ∀k:Fin 9,∀x y z:Bool,D (singSite 4)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 4) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 4)) (external 19 M (singSite 0)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_1 : ∀k:Fin 9,∀x y z:Bool,D (singSite 4)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 4) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 4)) (external 19 M (singSite 1)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_2 : ∀k:Fin 9,∀x y z:Bool,D (singSite 4)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 4) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 4)) (external 19 M (singSite 2)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_3 : ∀k:Fin 9,∀x y z:Bool,D (singSite 4)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 4) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 4)) (external 19 M (singSite 3)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 3 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck8 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_4 : ∀k:Fin 9,∀x y z:Bool,D (singSite 4)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 4) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 4)) (external 19 M (singSite 4)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_5 : ∀k:Fin 9,∀x y z:Bool,D (singSite 4)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 4) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 4)) (external 19 M (singSite 5)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_6 : ∀k:Fin 9,∀x y z:Bool,D (singSite 4)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 4) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 4)) (external 19 M (singSite 6)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_7 : ∀k:Fin 9,∀x y z:Bool,D (singSite 4)=1→D (singSite 7)=1→D (singSite k)=1→(K (singSite 4) (singSite 7) x)^2≤1→(K (singSite 7) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 7) x*K (singSite 7) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 4)) (external 19 M (singSite 7)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 7 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4_8 : ∀k:Fin 9,∀x y z:Bool,D (singSite 4)=1→D (singSite 8)=1→D (singSite k)=1→(K (singSite 4) (singSite 8) x)^2≤1→(K (singSite 8) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite 8) x*K (singSite 8) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 4)) (external 19 M (singSite 8)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 8 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck9 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_0 : ∀k:Fin 9,∀x y z:Bool,D (singSite 5)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 5) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 5)) (external 19 M (singSite 0)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_1 : ∀k:Fin 9,∀x y z:Bool,D (singSite 5)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 5) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 5)) (external 19 M (singSite 1)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_2 : ∀k:Fin 9,∀x y z:Bool,D (singSite 5)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 5) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 5)) (external 19 M (singSite 2)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_3 : ∀k:Fin 9,∀x y z:Bool,D (singSite 5)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 5) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 5)) (external 19 M (singSite 3)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_4 : ∀k:Fin 9,∀x y z:Bool,D (singSite 5)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 5) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 5)) (external 19 M (singSite 4)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 4 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck10 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_5 : ∀k:Fin 9,∀x y z:Bool,D (singSite 5)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 5) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 5)) (external 19 M (singSite 5)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_6 : ∀k:Fin 9,∀x y z:Bool,D (singSite 5)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 5) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 5)) (external 19 M (singSite 6)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_7 : ∀k:Fin 9,∀x y z:Bool,D (singSite 5)=1→D (singSite 7)=1→D (singSite k)=1→(K (singSite 5) (singSite 7) x)^2≤1→(K (singSite 7) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 7) x*K (singSite 7) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 5)) (external 19 M (singSite 7)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 7 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5_8 : ∀k:Fin 9,∀x y z:Bool,D (singSite 5)=1→D (singSite 8)=1→D (singSite k)=1→(K (singSite 5) (singSite 8) x)^2≤1→(K (singSite 8) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite 8) x*K (singSite 8) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 5)) (external 19 M (singSite 8)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 8 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_0 : ∀k:Fin 9,∀x y z:Bool,D (singSite 6)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 6) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 6)) (external 19 M (singSite 0)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 0 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck11 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_1 : ∀k:Fin 9,∀x y z:Bool,D (singSite 6)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 6) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 6)) (external 19 M (singSite 1)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_2 : ∀k:Fin 9,∀x y z:Bool,D (singSite 6)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 6) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 6)) (external 19 M (singSite 2)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_3 : ∀k:Fin 9,∀x y z:Bool,D (singSite 6)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 6) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 6)) (external 19 M (singSite 3)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_4 : ∀k:Fin 9,∀x y z:Bool,D (singSite 6)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 6) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 6)) (external 19 M (singSite 4)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_5 : ∀k:Fin 9,∀x y z:Bool,D (singSite 6)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 6) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 6)) (external 19 M (singSite 5)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 5 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck12 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_6 : ∀k:Fin 9,∀x y z:Bool,D (singSite 6)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 6) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 6)) (external 19 M (singSite 6)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_7 : ∀k:Fin 9,∀x y z:Bool,D (singSite 6)=1→D (singSite 7)=1→D (singSite k)=1→(K (singSite 6) (singSite 7) x)^2≤1→(K (singSite 7) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 7) x*K (singSite 7) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 6)) (external 19 M (singSite 7)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 7 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6_8 : ∀k:Fin 9,∀x y z:Bool,D (singSite 6)=1→D (singSite 8)=1→D (singSite k)=1→(K (singSite 6) (singSite 8) x)^2≤1→(K (singSite 8) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite 8) x*K (singSite 8) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 6)) (external 19 M (singSite 8)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 8 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_7_0 : ∀k:Fin 9,∀x y z:Bool,D (singSite 7)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 7) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 7) (singSite k) z)^2≤1→K (singSite 7) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 7) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 7)) (external 19 M (singSite 0)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 7 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_7_1 : ∀k:Fin 9,∀x y z:Bool,D (singSite 7)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 7) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 7) (singSite k) z)^2≤1→K (singSite 7) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 7) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 7)) (external 19 M (singSite 1)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 7 1 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck13 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_7_2 : ∀k:Fin 9,∀x y z:Bool,D (singSite 7)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 7) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 7) (singSite k) z)^2≤1→K (singSite 7) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 7) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 7)) (external 19 M (singSite 2)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 7 2 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_7_3 : ∀k:Fin 9,∀x y z:Bool,D (singSite 7)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 7) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 7) (singSite k) z)^2≤1→K (singSite 7) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 7) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 7)) (external 19 M (singSite 3)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 7 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_7_4 : ∀k:Fin 9,∀x y z:Bool,D (singSite 7)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 7) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 7) (singSite k) z)^2≤1→K (singSite 7) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 7) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 7)) (external 19 M (singSite 4)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 7 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_7_5 : ∀k:Fin 9,∀x y z:Bool,D (singSite 7)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 7) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 7) (singSite k) z)^2≤1→K (singSite 7) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 7) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 7)) (external 19 M (singSite 5)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 7 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_7_6 : ∀k:Fin 9,∀x y z:Bool,D (singSite 7)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 7) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 7) (singSite k) z)^2≤1→K (singSite 7) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 7) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 7)) (external 19 M (singSite 6)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 7 6 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck14 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_7_7 : ∀k:Fin 9,∀x y z:Bool,D (singSite 7)=1→D (singSite 7)=1→D (singSite k)=1→(K (singSite 7) (singSite 7) x)^2≤1→(K (singSite 7) (singSite k) y)^2≤1→(K (singSite 7) (singSite k) z)^2≤1→K (singSite 7) (singSite 7) x*K (singSite 7) (singSite k) y*K (singSite 7) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 7)) (external 19 M (singSite 7)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 7 7 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_7_8 : ∀k:Fin 9,∀x y z:Bool,D (singSite 7)=1→D (singSite 8)=1→D (singSite k)=1→(K (singSite 7) (singSite 8) x)^2≤1→(K (singSite 8) (singSite k) y)^2≤1→(K (singSite 7) (singSite k) z)^2≤1→K (singSite 7) (singSite 8) x*K (singSite 8) (singSite k) y*K (singSite 7) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 7)) (external 19 M (singSite 8)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 7 8 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_8_0 : ∀k:Fin 9,∀x y z:Bool,D (singSite 8)=1→D (singSite 0)=1→D (singSite k)=1→(K (singSite 8) (singSite 0) x)^2≤1→(K (singSite 0) (singSite k) y)^2≤1→(K (singSite 8) (singSite k) z)^2≤1→K (singSite 8) (singSite 0) x*K (singSite 0) (singSite k) y*K (singSite 8) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 8)) (external 19 M (singSite 0)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 8 0 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_8_1 : ∀k:Fin 9,∀x y z:Bool,D (singSite 8)=1→D (singSite 1)=1→D (singSite k)=1→(K (singSite 8) (singSite 1) x)^2≤1→(K (singSite 1) (singSite k) y)^2≤1→(K (singSite 8) (singSite k) z)^2≤1→K (singSite 8) (singSite 1) x*K (singSite 1) (singSite k) y*K (singSite 8) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 8)) (external 19 M (singSite 1)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 8 1 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_8_2 : ∀k:Fin 9,∀x y z:Bool,D (singSite 8)=1→D (singSite 2)=1→D (singSite k)=1→(K (singSite 8) (singSite 2) x)^2≤1→(K (singSite 2) (singSite k) y)^2≤1→(K (singSite 8) (singSite k) z)^2≤1→K (singSite 8) (singSite 2) x*K (singSite 2) (singSite k) y*K (singSite 8) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 8)) (external 19 M (singSite 2)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 8 2 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck15 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_8_3 : ∀k:Fin 9,∀x y z:Bool,D (singSite 8)=1→D (singSite 3)=1→D (singSite k)=1→(K (singSite 8) (singSite 3) x)^2≤1→(K (singSite 3) (singSite k) y)^2≤1→(K (singSite 8) (singSite k) z)^2≤1→K (singSite 8) (singSite 3) x*K (singSite 3) (singSite k) y*K (singSite 8) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 8)) (external 19 M (singSite 3)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 8 3 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_8_4 : ∀k:Fin 9,∀x y z:Bool,D (singSite 8)=1→D (singSite 4)=1→D (singSite k)=1→(K (singSite 8) (singSite 4) x)^2≤1→(K (singSite 4) (singSite k) y)^2≤1→(K (singSite 8) (singSite k) z)^2≤1→K (singSite 8) (singSite 4) x*K (singSite 4) (singSite k) y*K (singSite 8) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 8)) (external 19 M (singSite 4)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 8 4 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_8_5 : ∀k:Fin 9,∀x y z:Bool,D (singSite 8)=1→D (singSite 5)=1→D (singSite k)=1→(K (singSite 8) (singSite 5) x)^2≤1→(K (singSite 5) (singSite k) y)^2≤1→(K (singSite 8) (singSite k) z)^2≤1→K (singSite 8) (singSite 5) x*K (singSite 5) (singSite k) y*K (singSite 8) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 8)) (external 19 M (singSite 5)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 8 5 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_8_6 : ∀k:Fin 9,∀x y z:Bool,D (singSite 8)=1→D (singSite 6)=1→D (singSite k)=1→(K (singSite 8) (singSite 6) x)^2≤1→(K (singSite 6) (singSite k) y)^2≤1→(K (singSite 8) (singSite k) z)^2≤1→K (singSite 8) (singSite 6) x*K (singSite 6) (singSite k) y*K (singSite 8) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 8)) (external 19 M (singSite 6)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 8 6 k x y z):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_8_7 : ∀k:Fin 9,∀x y z:Bool,D (singSite 8)=1→D (singSite 7)=1→D (singSite k)=1→(K (singSite 8) (singSite 7) x)^2≤1→(K (singSite 7) (singSite k) y)^2≤1→(K (singSite 8) (singSite k) z)^2≤1→K (singSite 8) (singSite 7) x*K (singSite 7) (singSite k) y*K (singSite 8) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 8)) (external 19 M (singSite 7)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 8 7 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929_threeCheck16 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_8_8 : ∀k:Fin 9,∀x y z:Bool,D (singSite 8)=1→D (singSite 8)=1→D (singSite k)=1→(K (singSite 8) (singSite 8) x)^2≤1→(K (singSite 8) (singSite k) y)^2≤1→(K (singSite 8) (singSite k) z)^2≤1→K (singSite 8) (singSite 8) x*K (singSite 8) (singSite k) y*K (singSite 8) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 8)) (external 19 M (singSite 8)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 8 8 k x y z):=by decide +kernel
end OddOrbit929
end

/- Module OddOrbit929 -/
section
namespace OddOrbit929
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dCheck : ∀p : Fin 19, D ⟨p.val,by omega⟩=diag cert (external 19 M ⟨p.val,by omega⟩) := by
 intro p
 exact dCheck0 p
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem kCheck : ∀p : Fin 19, ∀j:Fin 19,∀b:Bool,K ⟨p.val,by omega⟩ j b=value cert (external 19 M ⟨p.val,by omega⟩) (external 19 M j) b := by
 intro p
 by_cases h0 : p.val < 1
 · have z := kCheck0 ⟨p.val-0,by omega⟩
   have eq : p.val-0+0=p.val := by omega
   simpa only[eq] using z
 by_cases h1 : p.val < 2
 · have z := kCheck1 ⟨p.val-1,by omega⟩
   have eq : p.val-1+1=p.val := by omega
   simpa only[eq] using z
 by_cases h2 : p.val < 3
 · have z := kCheck2 ⟨p.val-2,by omega⟩
   have eq : p.val-2+2=p.val := by omega
   simpa only[eq] using z
 by_cases h3 : p.val < 4
 · have z := kCheck3 ⟨p.val-3,by omega⟩
   have eq : p.val-3+3=p.val := by omega
   simpa only[eq] using z
 by_cases h4 : p.val < 5
 · have z := kCheck4 ⟨p.val-4,by omega⟩
   have eq : p.val-4+4=p.val := by omega
   simpa only[eq] using z
 by_cases h5 : p.val < 6
 · have z := kCheck5 ⟨p.val-5,by omega⟩
   have eq : p.val-5+5=p.val := by omega
   simpa only[eq] using z
 by_cases h6 : p.val < 7
 · have z := kCheck6 ⟨p.val-6,by omega⟩
   have eq : p.val-6+6=p.val := by omega
   simpa only[eq] using z
 by_cases h7 : p.val < 8
 · have z := kCheck7 ⟨p.val-7,by omega⟩
   have eq : p.val-7+7=p.val := by omega
   simpa only[eq] using z
 by_cases h8 : p.val < 9
 · have z := kCheck8 ⟨p.val-8,by omega⟩
   have eq : p.val-8+8=p.val := by omega
   simpa only[eq] using z
 by_cases h9 : p.val < 10
 · have z := kCheck9 ⟨p.val-9,by omega⟩
   have eq : p.val-9+9=p.val := by omega
   simpa only[eq] using z
 by_cases h10 : p.val < 11
 · have z := kCheck10 ⟨p.val-10,by omega⟩
   have eq : p.val-10+10=p.val := by omega
   simpa only[eq] using z
 by_cases h11 : p.val < 12
 · have z := kCheck11 ⟨p.val-11,by omega⟩
   have eq : p.val-11+11=p.val := by omega
   simpa only[eq] using z
 by_cases h12 : p.val < 13
 · have z := kCheck12 ⟨p.val-12,by omega⟩
   have eq : p.val-12+12=p.val := by omega
   simpa only[eq] using z
 by_cases h13 : p.val < 14
 · have z := kCheck13 ⟨p.val-13,by omega⟩
   have eq : p.val-13+13=p.val := by omega
   simpa only[eq] using z
 by_cases h14 : p.val < 15
 · have z := kCheck14 ⟨p.val-14,by omega⟩
   have eq : p.val-14+14=p.val := by omega
   simpa only[eq] using z
 by_cases h15 : p.val < 16
 · have z := kCheck15 ⟨p.val-15,by omega⟩
   have eq : p.val-15+15=p.val := by omega
   simpa only[eq] using z
 by_cases h16 : p.val < 17
 · have z := kCheck16 ⟨p.val-16,by omega⟩
   have eq : p.val-16+16=p.val := by omega
   simpa only[eq] using z
 by_cases h17 : p.val < 18
 · have z := kCheck17 ⟨p.val-17,by omega⟩
   have eq : p.val-17+17=p.val := by omega
   simpa only[eq] using z
 have z := kCheck18 ⟨p.val-18,by omega⟩
 have eq : p.val-18+18=p.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem dRange : ∀i:Fin 19,D i= -1∨D i=0∨D i=1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem parity : ∀i j:Fin 19,∀b:Bool,D i=1→D j=1→K i j b%2=1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem sing : ∀i:Fin 19,D i=1→∃j:Fin 9,i=singSite j:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem oneCheck : ∀p : Fin 19, let i:Fin 19:=⟨p.val,by omega⟩;D i<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (oneCS (external 19 M i)) oneEd) targets1 (oneRoute i) := by
 intro p
 exact oneCheck0 p
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem twoCheck : ∀p : Fin 19, let i:Fin 19:=⟨p.val,by omega⟩;∀j:Fin 19,∀b:Bool,0 ≤ D i→0 ≤ D j→D i*D j<(K i j b)^2→RouteOK (by omega) 9 (sourceN (raw 9 A) (pairCS (external 19 M i) (external 19 M j)) (pairEd b)) targets2 (twoRoute i j b) := by
 intro p
 by_cases h0 : p.val < 1
 · have z := twoCheck0 ⟨p.val-0,by omega⟩
   have eq : p.val-0+0=p.val := by omega
   simpa only[eq] using z
 by_cases h1 : p.val < 2
 · have z := twoCheck1 ⟨p.val-1,by omega⟩
   have eq : p.val-1+1=p.val := by omega
   simpa only[eq] using z
 by_cases h2 : p.val < 3
 · have z := twoCheck2 ⟨p.val-2,by omega⟩
   have eq : p.val-2+2=p.val := by omega
   simpa only[eq] using z
 by_cases h3 : p.val < 4
 · have z := twoCheck3 ⟨p.val-3,by omega⟩
   have eq : p.val-3+3=p.val := by omega
   simpa only[eq] using z
 by_cases h4 : p.val < 5
 · have z := twoCheck4 ⟨p.val-4,by omega⟩
   have eq : p.val-4+4=p.val := by omega
   simpa only[eq] using z
 by_cases h5 : p.val < 6
 · have z := twoCheck5 ⟨p.val-5,by omega⟩
   have eq : p.val-5+5=p.val := by omega
   simpa only[eq] using z
 by_cases h6 : p.val < 7
 · have z := twoCheck6 ⟨p.val-6,by omega⟩
   have eq : p.val-6+6=p.val := by omega
   simpa only[eq] using z
 by_cases h7 : p.val < 8
 · have z := twoCheck7 ⟨p.val-7,by omega⟩
   have eq : p.val-7+7=p.val := by omega
   simpa only[eq] using z
 by_cases h8 : p.val < 9
 · have z := twoCheck8 ⟨p.val-8,by omega⟩
   have eq : p.val-8+8=p.val := by omega
   simpa only[eq] using z
 by_cases h9 : p.val < 10
 · have z := twoCheck9 ⟨p.val-9,by omega⟩
   have eq : p.val-9+9=p.val := by omega
   simpa only[eq] using z
 by_cases h10 : p.val < 11
 · have z := twoCheck10 ⟨p.val-10,by omega⟩
   have eq : p.val-10+10=p.val := by omega
   simpa only[eq] using z
 by_cases h11 : p.val < 12
 · have z := twoCheck11 ⟨p.val-11,by omega⟩
   have eq : p.val-11+11=p.val := by omega
   simpa only[eq] using z
 by_cases h12 : p.val < 13
 · have z := twoCheck12 ⟨p.val-12,by omega⟩
   have eq : p.val-12+12=p.val := by omega
   simpa only[eq] using z
 by_cases h13 : p.val < 14
 · have z := twoCheck13 ⟨p.val-13,by omega⟩
   have eq : p.val-13+13=p.val := by omega
   simpa only[eq] using z
 by_cases h14 : p.val < 15
 · have z := twoCheck14 ⟨p.val-14,by omega⟩
   have eq : p.val-14+14=p.val := by omega
   simpa only[eq] using z
 by_cases h15 : p.val < 16
 · have z := twoCheck15 ⟨p.val-15,by omega⟩
   have eq : p.val-15+15=p.val := by omega
   simpa only[eq] using z
 by_cases h16 : p.val < 17
 · have z := twoCheck16 ⟨p.val-16,by omega⟩
   have eq : p.val-16+16=p.val := by omega
   simpa only[eq] using z
 by_cases h17 : p.val < 18
 · have z := twoCheck17 ⟨p.val-17,by omega⟩
   have eq : p.val-17+17=p.val := by omega
   simpa only[eq] using z
 have z := twoCheck18 ⟨p.val-18,by omega⟩
 have eq : p.val-18+18=p.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_0:∀j:Fin 9,∀k:Fin 9,∀x y z:Bool,D (singSite 0)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 0) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 0) (singSite k) z)^2≤1→K (singSite 0) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 0) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 0)) (external 19 M (singSite j)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 0 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_0_0
 · exact threeCheck_0_1
 · exact threeCheck_0_2
 · exact threeCheck_0_3
 · exact threeCheck_0_4
 · exact threeCheck_0_5
 · exact threeCheck_0_6
 · exact threeCheck_0_7
 · exact threeCheck_0_8
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_1:∀j:Fin 9,∀k:Fin 9,∀x y z:Bool,D (singSite 1)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 1) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 1) (singSite k) z)^2≤1→K (singSite 1) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 1) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 1)) (external 19 M (singSite j)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 1 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_1_0
 · exact threeCheck_1_1
 · exact threeCheck_1_2
 · exact threeCheck_1_3
 · exact threeCheck_1_4
 · exact threeCheck_1_5
 · exact threeCheck_1_6
 · exact threeCheck_1_7
 · exact threeCheck_1_8
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_2:∀j:Fin 9,∀k:Fin 9,∀x y z:Bool,D (singSite 2)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 2) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 2) (singSite k) z)^2≤1→K (singSite 2) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 2) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 2)) (external 19 M (singSite j)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 2 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_2_0
 · exact threeCheck_2_1
 · exact threeCheck_2_2
 · exact threeCheck_2_3
 · exact threeCheck_2_4
 · exact threeCheck_2_5
 · exact threeCheck_2_6
 · exact threeCheck_2_7
 · exact threeCheck_2_8
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_3:∀j:Fin 9,∀k:Fin 9,∀x y z:Bool,D (singSite 3)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 3) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 3) (singSite k) z)^2≤1→K (singSite 3) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 3) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 3)) (external 19 M (singSite j)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 3 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_3_0
 · exact threeCheck_3_1
 · exact threeCheck_3_2
 · exact threeCheck_3_3
 · exact threeCheck_3_4
 · exact threeCheck_3_5
 · exact threeCheck_3_6
 · exact threeCheck_3_7
 · exact threeCheck_3_8
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_4:∀j:Fin 9,∀k:Fin 9,∀x y z:Bool,D (singSite 4)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 4) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 4) (singSite k) z)^2≤1→K (singSite 4) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 4) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 4)) (external 19 M (singSite j)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 4 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_4_0
 · exact threeCheck_4_1
 · exact threeCheck_4_2
 · exact threeCheck_4_3
 · exact threeCheck_4_4
 · exact threeCheck_4_5
 · exact threeCheck_4_6
 · exact threeCheck_4_7
 · exact threeCheck_4_8
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_5:∀j:Fin 9,∀k:Fin 9,∀x y z:Bool,D (singSite 5)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 5) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 5) (singSite k) z)^2≤1→K (singSite 5) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 5) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 5)) (external 19 M (singSite j)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 5 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_5_0
 · exact threeCheck_5_1
 · exact threeCheck_5_2
 · exact threeCheck_5_3
 · exact threeCheck_5_4
 · exact threeCheck_5_5
 · exact threeCheck_5_6
 · exact threeCheck_5_7
 · exact threeCheck_5_8
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_6:∀j:Fin 9,∀k:Fin 9,∀x y z:Bool,D (singSite 6)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 6) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 6) (singSite k) z)^2≤1→K (singSite 6) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 6) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 6)) (external 19 M (singSite j)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 6 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_6_0
 · exact threeCheck_6_1
 · exact threeCheck_6_2
 · exact threeCheck_6_3
 · exact threeCheck_6_4
 · exact threeCheck_6_5
 · exact threeCheck_6_6
 · exact threeCheck_6_7
 · exact threeCheck_6_8
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_7:∀j:Fin 9,∀k:Fin 9,∀x y z:Bool,D (singSite 7)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 7) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 7) (singSite k) z)^2≤1→K (singSite 7) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 7) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 7)) (external 19 M (singSite j)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 7 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_7_0
 · exact threeCheck_7_1
 · exact threeCheck_7_2
 · exact threeCheck_7_3
 · exact threeCheck_7_4
 · exact threeCheck_7_5
 · exact threeCheck_7_6
 · exact threeCheck_7_7
 · exact threeCheck_7_8
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck_8:∀j:Fin 9,∀k:Fin 9,∀x y z:Bool,D (singSite 8)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite 8) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite 8) (singSite k) z)^2≤1→K (singSite 8) (singSite j) x*K (singSite j) (singSite k) y*K (singSite 8) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite 8)) (external 19 M (singSite j)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute 8 j k x y z):=by
 intro j;fin_cases j
 · exact threeCheck_8_0
 · exact threeCheck_8_1
 · exact threeCheck_8_2
 · exact threeCheck_8_3
 · exact threeCheck_8_4
 · exact threeCheck_8_5
 · exact threeCheck_8_6
 · exact threeCheck_8_7
 · exact threeCheck_8_8
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem threeCheck:∀i j:Fin 9,∀k:Fin 9,∀x y z:Bool,D (singSite i)=1→D (singSite j)=1→D (singSite k)=1→(K (singSite i) (singSite j) x)^2≤1→(K (singSite j) (singSite k) y)^2≤1→(K (singSite i) (singSite k) z)^2≤1→K (singSite i) (singSite j) x*K (singSite j) (singSite k) y*K (singSite i) (singSite k) z<0→RouteOK (by omega) 9 (sourceN (raw 9 A) (threeCS (external 19 M (singSite i)) (external 19 M (singSite j)) (external 19 M (singSite k))) (threeEd x y z)) targets3 (threeRoute i j k x y z):=by
 intro i;fin_cases i
 · exact threeCheck_0
 · exact threeCheck_1
 · exact threeCheck_2
 · exact threeCheck_3
 · exact threeCheck_4
 · exact threeCheck_5
 · exact threeCheck_6
 · exact threeCheck_7
 · exact threeCheck_8
end OddOrbit929
end

/- Module OddCycleSolve929 -/
section
namespace OddCycleSolve929
open scoped Matrix
open SimpleGraph ErdosSparseInertia ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddSignRemainder29 OddSelect29 OddCycleRoute29 OddOrbit929
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem solve(e:Fin 9→V)(be:fits G e (raw 9 A))(minimal:∀k,OddLength G k → 9 ≤ k)
 (all1:∀i:Fin targets1.size,Occurs G (raw 10 (targets1[i.val]?.getD #[]))→IsC5 G)
 (all2:∀i:Fin targets2.size,Occurs G (raw 11 (targets2[i.val]?.getD #[]))→IsC5 G)
 (all3:∀i:Fin targets3.size,Occurs G (raw 12 (targets3[i.val]?.getD #[]))→IsC5 G):IsC5 G:=by
 classical
 let l(u:V):Fin 19:=Classical.choose (maskCover G e M bad be minimal maskCheck u)
 have le(u:V):external 19 M (l u)=number G e u:=Classical.choose_spec (maskCover G e M bad be minimal maskCheck u)
 have dd(u:V):D (l u)=intK G cert e u u:=by
  rw[dCheck,le,intDiag]
 have kk(u v:V):K (l u) (l v) (decide (G.Adj u v))=intK G cert e u v:=by
  rw[kCheck,le,le];rfl
 apply select G cert e
 · intro u;rw[←dd];exact dRange (l u)
 · intro u v du dv
   rw[←kk];exact parity (l u) (l v) _ (dd u ▸ du) (dd v ▸ dv)
 · intro u h
   have h':D (l u)<0:=by rwa[dd]
   have hh:=actualOne G e be u
   rw[←le]at hh
   exact routeOK G (by omega) hh minimal targets1 (oneRoute (l u)) (oneCheck (l u) h') all1
 · intro u v du dv ng
   have hh:=OddAnchorBase29.actualPair G e be u v
   rw[←le u,←le v]at hh
   have ddu:0 ≤ D (l u):=by rwa[dd]
   have ddv:0 ≤ D (l v):=by rwa[dd]
   have neg:D (l u)*D (l v)<(K (l u) (l v) (decide (G.Adj u v)))^2:=by rwa[dd,dd,kk]
   exact routeOK G (by omega) hh minimal targets2 (twoRoute (l u) (l v) _) (twoCheck (l u) (l v) _ ddu ddv neg) all2
 · intro u v w du dv dw uv vw uw ng
   have du':D (l u)=1:=by rwa[dd]
   have dv':D (l v)=1:=by rwa[dd]
   have dw':D (l w)=1:=by rwa[dd]
   obtain ⟨i,ei⟩:=sing (l u) du'
   obtain ⟨j,ej⟩:=sing (l v) dv'
   obtain ⟨k,ek⟩:=sing (l w) dw'
   have hh:=actualThree G e be u v w
   rw[←le u,←le v,←le w,ei,ej,ek]at hh
   have x:K (singSite i) (singSite j) (decide (G.Adj u v))=intK G cert e u v:=by rw[←ei,←ej,kk]
   have y:K (singSite j) (singSite k) (decide (G.Adj v w))=intK G cert e v w:=by rw[←ej,←ek,kk]
   have z:K (singSite i) (singSite k) (decide (G.Adj u w))=intK G cert e u w:=by rw[←ei,←ek,kk]
   have h:=threeCheck i j k (decide (G.Adj u v)) (decide (G.Adj v w)) (decide (G.Adj u w))
     (by rwa[←ei]) (by rwa[←ej]) (by rwa[←ek]) (by rwa[x]) (by rwa[y]) (by rwa[z]) (by rwa[x,y,z])
   exact routeOK G (by omega) hh minimal targets3 (threeRoute i j k _ _ _) h all3
 · intro ps
   exact OddAnchorPSD29.finishPSD G cert (by omega) e be minimal ps OddA9_029.M OddA9_029.zero OddA9_029.one OddA9_029.both OddA9_029.rows OddA9_029.bad
    (by decide +kernel) (by unfold Function.Injective;decide +kernel) OddA9_029.rowCheck OddA9_029.pairCheck
    (by decide +kernel) (by decide +kernel) (by decide +kernel) OddA9_029.roots OddA9_029.cn OddA9_029.cliqueCheck 0 (by decide +kernel) (by decide +kernel)
    OddA9_029.trees OddA9_029.ix OddA9_029.treeCheck OddA9_029.rootCheck
end OddCycleSolve929
end

/- Module OddFast29 -/
section
namespace OddFast29
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 ErdosFiniteObstruction Finset
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem bitSub{a b:ℕ}(h:a&&&b=a){i:ℕ}(ha:a.testBit i=true):b.testBit i=true:=by
 have eq:=congrArg (fun x:ℕ=>x.testBit i) h
 simpa only[Nat.testBit_and,ha,Bool.true_and] using eq
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem memSites{n a:ℕ}{i:Fin n}:i∈CliqueCover29.sites n a↔a.testBit i.val=true:=by simp[CliqueCover29.sites]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def FastClique(n:ℕ)(A roots:Array ℕ)(nodes:Array CliqueCover29.Node)(k:ℕ):Prop:=
 let z:=nodes[k]?.getD default
 match z.root with
 | some r=>r<roots.size∧z.mask &&& (roots[r]?.getD 0)=z.mask
 | none=>∃u:Fin n,u.val=z.pivot∧z.mask.testBit u.val=true∧
   ∀v:Fin n,z.mask.testBit v.val=true→CliqueCover29.compat n A u v=false→
    let l:=z.child[v.val]?.getD 0
    let w:=z.mask &&& (2^v.val ||| (A[v.val]?.getD 0))
    l<k∧w &&& (nodes[l]?.getD default).mask=w
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n:ℕ)(A roots:Array ℕ)(nodes:Array CliqueCover29.Node)(k:ℕ):Decidable (FastClique n A roots nodes k):=by
 unfold FastClique;dsimp only;split <;> infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem fastCliqueSound(n:ℕ)(A roots:Array ℕ)(nodes:Array CliqueCover29.Node)(k:ℕ)
 (h:FastClique n A roots nodes k):CliqueCover29.valid n A roots nodes k:=by
 let z:=nodes[k]?.getD default
 change (match z.root with | some r=>_ | none=>_) at h
 change CliqueCover29.nodeValid n A roots nodes k z
 cases ec:z.root with
 | some r=>
  rw[ec]at h
  simp only[CliqueCover29.nodeValid,ec]
  exact ⟨h.1,fun i hi=>memSites.mpr (bitSub h.2 (memSites.mp hi))⟩
 | none=>
  rw[ec]at h
  simp only[CliqueCover29.nodeValid,ec]
  obtain ⟨u,ev,hu,h⟩:=h
  refine ⟨u,ev,memSites.mpr hu,?_⟩
  intro v hv no
  obtain ⟨lt,cc⟩:=h v (memSites.mp hv) no
  refine ⟨lt,fun i hi c=>memSites.mpr (bitSub cc ?_)⟩
  rw[Nat.testBit_and,Nat.testBit_or,memSites.mp hi,Bool.true_and]
  rcases c with eq|e
  · subst i;simp
  · simp only[CliqueCover29.compat]at e;rw[e,Bool.or_true]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def FastC5{n:ℕ}(z:OddMapTree29.Node n)(c bins:Array ℕ):Prop:=
 (∀i:Fin n,∀k:Fin 5,(bins[k.val]?.getD 0).testBit i.val=decide (OddMapTree29.shade c i=k)) ∧
 ∀i:Fin n,z.mask.testBit i.val=true→
  let row:=(z.upper[i.val]?.getD 0) &&& z.mask
  let allowed:=(bins[(OddMapTree29.shade c i+1).val]?.getD 0) ||| (bins[(OddMapTree29.shade c i-1).val]?.getD 0)
  row &&& allowed=row
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n:ℕ}(z:OddMapTree29.Node n)(c bins:Array ℕ):Decidable (FastC5 z c bins):=by unfold FastC5;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem fastC5Sound{n:ℕ}(z:OddMapTree29.Node n)(c bins:Array ℕ)(ok:FastC5 z c bins):OddMapTree29.C5OK z c:=by
 intro i hi j hj ed
 have hx:=ok.2 i (memSites.mp hi)
 have eb:((z.upper[i.val]?.getD 0)&&&z.mask).testBit j.val=true:=by
  rw[Nat.testBit_and,memSites.mp hj,Bool.and_true];exact ed
 have q:=bitSub hx eb
 rw[Nat.testBit_or,ok.1,ok.1,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]at q
 have test:∀i j:Fin 5,j=i+1∨j=i-1→CycleAdj 5 i.val j.val:=by decide +kernel
 exact test _ _ q
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def FastMap{n g:ℕ}(req:Fin n→Bool)(fixed:Fin n→Fin n→Bool)(nodes:Array (OddMapTree29.Node n))(bins:Array (Array ℕ))(k:ℕ):Prop:=
 let z:=nodes[k]?.getD default
 match z.colors with
 | some c=>FastC5 z c (bins[k]?.getD #[])
 | none=>OddMapTree29.Valid (g:=g) req fixed nodes k
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance{n g:ℕ}(req:Fin n→Bool)(fixed:Fin n→Fin n→Bool)(nodes:Array (OddMapTree29.Node n))(bins:Array (Array ℕ))(k:ℕ):Decidable (FastMap (g:=g) req fixed nodes bins k):=by
 unfold FastMap;dsimp only;split <;> infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem fastMapSound{n g:ℕ}(req:Fin n→Bool)(fixed:Fin n→Fin n→Bool)(nodes:Array (OddMapTree29.Node n))(bins:Array (Array ℕ))(k:ℕ)
 (h:FastMap (g:=g) req fixed nodes bins k):OddMapTree29.Valid (g:=g) req fixed nodes k:=by
 let z:=nodes[k]?.getD default
 change (match z.colors with | some c=>_ | none=>_) at h
 cases ec:z.colors with
 | some c=>
  rw[ec]at h
  change (match z.colors with | some c=>_ | none=>_)
  rw[ec];exact fastC5Sound z c _ h
 | none=>rw[ec]at h;exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def FastRoot(n m:ℕ)(roots ix U:Array ℕ)(trees:Array (OddMapTree29.Node (n+m)))(r:Fin roots.size):Prop:=
 let k:=ix[r.val]?.getD 0
 let z:=trees[k]?.getD default
 k<trees.size ∧
 (∀i:Fin (n+m), (if h:i.val<n then True else ⟨i.val-n,by omega⟩∈CliqueCover29.sites m (roots[r.val]?.getD 0))→i∈CliqueCover29.sites (n+m) z.mask) ∧
 z.upper=U
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n m:ℕ)(roots ix U:Array ℕ)(trees:Array (OddMapTree29.Node (n+m)))(r:Fin roots.size):Decidable (FastRoot n m roots ix U trees r):=by unfold FastRoot;dsimp only;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem fastRootSound(n m:ℕ)(a M one roots ix U:Array ℕ)(trees:Array (OddMapTree29.Node (n+m)))(r:Fin roots.size)
 (eq:∀i j:Fin (n+m),full n m a M one i j=raw (n+m) U i j)
 (h:FastRoot n m roots ix U trees r):RootOK n m a M one roots ix trees r:=by
 refine ⟨h.1,h.2.1,?_⟩
 intro i j ed
 change cell (trees[ix[r.val]?.getD 0]?.getD default).upper i.val j.val=true
 rw[h.2.2]
 change raw (n+m) U i j=true
 rw[←eq];exact ed

variable {V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cycleFront{n g:ℕ}(hn:g≤n)(e:Fin n→V)(i:Fin g):V:=e ⟨i.val,by omega⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem prefixNumber{n g:ℕ}(hn:g≤n)(e:Fin n→V)(u:V):
 number G (cycleFront hn e) u=number G e u%2^g:=by
 apply Nat.eq_of_testBit_eq
 intro i;rw[Nat.testBit_mod_two_pow]
 by_cases hi:i<g
 · simp only[hi,decide_true,Bool.true_and]
   have p:=bit G (cycleFront hn e) u ⟨i,hi⟩
   have q:=bit G e u ⟨i,by omega⟩
   exact Bool.eq_iff_iff.mpr (p.trans q.symm)
 · simp only[hi,decide_false,Bool.false_and]
   apply Nat.testBit_lt_two_pow
   exact (bound _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def SmallRow(n q g m:ℕ){a:Array ℕ}(t:Cert n q a)(M:Array ℕ)(k:ℕ)(w:List ℕ):Prop:=
 (∃i:Fin (n+m),labelBits a M i=k) ∨
 shortAt (show 0<n+1 by omega) g (sourceN (raw n a) (oneCS k) oneEd) w ∨
 diag t k<0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance(n q g m:ℕ){a:Array ℕ}(t:Cert n q a)(M:Array ℕ)(k:ℕ)(w:List ℕ):Decidable (SmallRow n q g m t M k w):=by unfold SmallRow;infer_instance
variable [Fintype V][DecidableEq V]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem restrictedRows{n q g m r:ℕ}{a cy:Array ℕ}(t:Cert n q a)(e:Fin n→V)(be:fits G e (raw n a))
 (hn:g≤n)(cyFit:fits G (cycleFront hn e) (raw g cy))
 (min:∀k,OddLength G k → g ≤ k)
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤q)
 (C M:Array ℕ)(bad rows:Array (List ℕ))
 (mask:∀k:Fin (2^g),OddSelect29.MaskOK g g r cy C bad k)
 (ok:∀i:Fin r,∀j:Fin (2^(n-g)),SmallRow n q g m t M (external r C i+2^g*j.val) (rows[i.val*2^(n-g)+j.val]?.getD []))(u:V):
 ∃i:Fin (n+m),labelBits a M i=number G e u:=by
 obtain ⟨i,h⟩:=OddSelect29.maskCover G (cycleFront hn e) C bad cyFit min mask u
 rw[prefixNumber G hn e u]at h
 let d:=number G e u
 have lt:d<2^n:=bound _
 have pos:0<2^g:=by positivity
 have dl:d/2^g<2^(n-g):=by
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw[←pow_add,Nat.sub_add_cancel hn];exact lt
 let j:Fin (2^(n-g)):=⟨d/2^g,dl⟩
 have hd:external r C i+2^g*j.val=d:=by
  rw[h];exact Nat.mod_add_div d (2^g)
 have row:=ok i j
 rw[hd]at row
 rcases row with z|z|z
 · exact z
 · exact False.elim (shortAtNo G (by omega) (actualOne G e be u) min _ z)
 · exact False.elim ((not_lt_of_ge (pairBound G t e be cap u u).1) z)
end OddFast29
end

/- Module OddAnchorCloseFast29 -/
section
namespace OddAnchorCloseFast29
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 ErdosFiniteObstruction Finset OddAnchorClose29
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem finishFast{n q g m:ℕ}{a:Array ℕ}(t:Cert n q a)(hn:0<n)(e:Fin n→V)(be:fits G e (raw n a))
 (minimal:∀k,OddLength G k → g ≤ k)
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤q)
 (M zero one both:Array ℕ)(bad:Array (List ℕ))
 (rowCover:∀u:V,∃i:Fin (n+m),labelBits a M i=number G e u)
 (boundA:∀i:Fin n,a[i.val]?.getD 0<2^n)
 (distinct:Function.Injective (labelBits (n:=n) (m:=m) a M))

 (pairOK:∀i j:Fin m,∀b,PairOK n q g m t M zero one bad i j b)
 (comp:∀i j:Fin m, CliqueCover29.compat m both i j=(cell zero i.val j.val || cell one i.val j.val))
 (sy:∀i j,CliqueCover29.compat m both i j=CliqueCover29.compat m both j i)
 (no:∀i,CliqueCover29.compat m both i i=false)
 (roots:Array ℕ)(cn:Array CliqueCover29.Node)
 (cOK:∀k:Fin cn.size,CliqueCover29.valid m both roots cn k.val)
 (ck:ℕ)(ckin:ck<cn.size)(cfull:∀i:Fin m,i∈CliqueCover29.sites m (cn[ck]?.getD default).mask)
 (trees:Array (OddMapTree29.Node (n+m)))(ix:Array ℕ)
 (treeOK:∀k:Fin trees.size,OddMapTree29.Valid (g:=g) (required n m) (fixed n m a M zero one) trees k.val)
 (rootOK:∀r:Fin roots.size,RootOK n m a M one roots ix trees r):
 ∃f:V→Fin 5,∀u v,G.Adj u v → (f v=f u+1∨f u=f v+1):=by
 classical
 let lab(u:V):Fin (n+m):=Classical.choose (rowCover u)
 have labEq(u:V):labelBits a M (lab u)=number G e u:=Classical.choose_spec (rowCover u)
 have anc(i:Fin n):lab (e i)=front n m i:=by
  apply distinct
  rw[labEq,anchorNumber G e be boundA]
  simp only[labelBits,front,i.isLt,if_true]
 let T:Finset (Fin (n+m)):=univ.image lab
 have pre(i:Fin (n+m))(hi:i∈T):∃u:V,lab u=i:=by
  obtain ⟨u,_,h⟩:=mem_image.mp hi;exact ⟨u,h⟩
 let rep(i:Fin (n+m)):V:=if h:i∈T then Classical.choose (pre i h) else e ⟨0,hn⟩
 have rlab(i:Fin (n+m))(hi:i∈T):lab (rep i)=i:=by
  simp only[rep,dif_pos hi];exact Classical.choose_spec (pre i hi)
 have rnum(i:Fin (n+m))(hi:i∈T):number G e (rep i)=labelBits a M i:=by
  rw[←labEq,rlab i hi]
 let E(i j:Fin (n+m)):Prop:=G.Adj (rep i) (rep j)
 have labT(u:V):lab u∈T:=mem_image.mpr ⟨u,mem_univ _,rfl⟩
 have rreq(i:Fin (n+m))(hr:required n m i=true):i∈T:=by
  have h:i.val<n:=of_decide_eq_true hr
  let j:Fin n:=⟨i.val,h⟩
  have ef:front n m j=i:=Fin.ext rfl
  rw[←ef,←anc];exact labT _
 have anchorEdge(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(h:i.val<n):
 E i j ↔ (labelBits a M j).testBit i.val=true:=by
  let l:Fin n:=⟨i.val,h⟩
  have rw1:number G e (rep i)=number G e (e l):=by
   rw[rnum i hi,anchorNumber G e be boundA]
   simp only[labelBits,h,if_true,l]
  have z:=sameRow G t e be cap (rep i) (e l) rw1 (rep j)
  exact z.trans ((bit G e (rep j) l).symm.trans (by rw[rnum j hj]))
 have anchorSym(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(h:i.val<n):
 E i j↔full n m a M one i j=true:=by
  rw[anchorEdge i j hi hj h]
  by_cases hjn:j.val<n
  · have eq:raw n a ⟨i.val,h⟩ ⟨j.val,hjn⟩=raw n a ⟨j.val,hjn⟩ ⟨i.val,h⟩:=by
     apply Bool.eq_iff_iff.mpr
     exact (be _ _).symm.trans ((G.adj_comm _ _).trans (be _ _))
    simpa only[full,sourceN,dif_pos h,dif_pos hjn,labelBits,if_pos hjn,raw,cell] using congrArg (·=true) eq.symm |>.to_iff
  · simp only[full,sourceN,dif_pos h,dif_neg hjn,labelBits,if_neg hjn,external]
 have pairPresent(i j:Fin m)(hi:back n m i∈T)(hj:back n m j∈T)(ne:i≠j):
 (if decide (E (back n m i) (back n m j)) then cell one i.val j.val else cell zero i.val j.val)=true:=by
  apply pairCover G t e be minimal cap M zero one bad pairOK i j ne
  · rw[rnum _ hi];simp [labelBits,back,external]
  · rw[rnum _ hj];simp [labelBits,back,external]
 have upper(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(ed:E i j):full n m a M one i j=true:=by
  by_cases h:i.val<n
  · exact (anchorSym i j hi hj h).mp ed
  by_cases h':j.val<n
  · have z:full n m a M one j i=true:=(anchorSym j i hj hi h').mp ed.symm
    simpa only[full,sourceN,dif_neg h,dif_pos h'] using z
  let u:Fin m:=⟨i.val-n,by omega⟩
  let v:Fin m:=⟨j.val-n,by omega⟩
  have ei:back n m u=i:=Fin.ext (by simp[back,u];omega)
  have ej:back n m v=j:=Fin.ext (by simp[back,v];omega)
  have ne:u≠v:=by
   intro eq
   have same:i=j:=ei.symm.trans (eq ▸ ej)
   exact G.loopless.irrefl _ (same ▸ ed)
  have z:=pairPresent u v (ei ▸ hi) (ej ▸ hj) ne
  rw[ei,ej,decide_eq_true ed]at z
  simp only[if_true]at z
  simpa only[full,sourceN,dif_neg h,dif_neg h',raw,u,v] using z
 have must(i j:Fin (n+m))(hi:i∈T)(hj:j∈T)(ed:fixed n m a M zero one i j=true):E i j:=by
  by_cases h:i.val<n
  · apply (anchorSym i j hi hj h).mpr
    by_cases h':j.val<n
    · simpa only[fixed,full,sourceN,dif_pos h,dif_pos h'] using ed
    · simpa only[fixed,full,sourceN,dif_pos h,dif_neg h'] using ed
  by_cases h':j.val<n
  · apply Adj.symm;apply (anchorSym j i hj hi h').mpr
    simpa only[fixed,full,sourceN,dif_neg h,dif_pos h'] using ed
  let u:Fin m:=⟨i.val-n,by omega⟩
  let v:Fin m:=⟨j.val-n,by omega⟩
  have ei:back n m u=i:=Fin.ext (by simp[back,u];omega)
  have ej:back n m v=j:=Fin.ext (by simp[back,v];omega)
  have ed':cell one u.val v.val=true∧cell zero u.val v.val=false:=by
   simpa only[fixed,sourceN,dif_neg h,dif_neg h',Bool.and_eq_true,Bool.not_eq_true',u,v] using ed
  have ne:u≠v:=by
   intro eq
   have z:=no u
   rw[comp]at z
   have eo:=ed'.1
   rw[←eq]at eo
   simp[eo]at z
  by_contra ff
  have z:=pairPresent u v (ei ▸ hi) (ej ▸ hj) ne
  rw[ei,ej,decide_eq_false ff]at z
  simp[ed'.2]at z
 let S:Finset (Fin m):=univ.filter fun i=>back n m i∈T
 have sc:CliqueCover29.Cliq m both S:=by
  intro i hi j hj ne
  have p:=pairPresent i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 ne
  rw[comp]
  cases cc:decide (E (back n m i) (back n m j)) <;> simp_all
 obtain ⟨r,rr⟩:=CliqueCover29.covers m both roots cn sy no cOK ck ckin cfull S sc
 let k:=ix[r.val]?.getD 0
 have rk:=rootOK r
 have tk:k<trees.size:=rk.1
 have sub:T⊆CliqueCover29.sites (n+m) (trees[k]?.getD default).mask:=by
  intro i hi
  apply rk.2.1
  by_cases h:i.val<n
  · simp[h]
  · simp only[dif_neg h]
    let j:Fin m:=⟨i.val-n,by omega⟩
    apply rr
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change back n m j∈T
    have eq:back n m j=i:=by apply Fin.ext;simp[back,j];omega
    rw[eq];exact hi
 have dom:∀i∈T,∀j∈T,E i j→OddMapTree29.edge (trees[k]?.getD default) i j=true:=by
  intro i hi j hj ed;exact rk.2.2 i j (upper i j hi hj ed)
 have short:OddMapTree29.NoShort g T E:=by
  intro s l od lt _ chain
  have hc:List.IsChain (fun i j=>decide (E i j)=true) (s::l++[s]):=chain.imp (fun _ _ h=>decide_eq_true h)
  exact shortNo G rep (A:=fun i j=>decide (E i j)) (fun i j=>by simp[E]) minimal s l hc od lt
 obtain ⟨f,hm⟩:=OddMapTree29.sound (required n m) (fixed n m a M zero one) trees treeOK T E (fun _ _ h=>h.symm) rreq (fun i hi j hj=>must i j hi hj) short k tk sub dom
 refine ⟨fun u=>f (lab u),?_⟩
 intro u v ed
 have uu:number G e (rep (lab u))=number G e u:=by rw[rnum _ (labT u),labEq]
 have vv:number G e (rep (lab v))=number G e v:=by rw[rnum _ (labT v),labEq]
 have h:=((sameRow G t e be cap (rep (lab u)) u uu v).mpr ed).symm
 have h':= ((sameRow G t e be cap (rep (lab v)) v vv (rep (lab u))).mpr h).symm
 exact stepFive _ _ (hm _ (labT u) _ (labT v) h')
end OddAnchorCloseFast29
end

/- Module OddAFast9_129Data -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def A : Array ℕ := #[770,5,10,20,40,80,160,320,129,1]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cert : Cert 10 5 A where
 D := ar 10 10 #[#[0,0,0,0,0,0,0,0,0,1],#[0,0,1,0,-1,0,1,0,-1,1],#[0,1,0,0,0,0,0,0,0,-1],#[0,0,0,0,1,0,-1,0,1,-1],#[0,-1,0,1,0,0,0,0,0,1],#[0,0,0,0,0,0,1,0,-1,1],#[0,1,0,-1,0,1,0,0,0,-1],#[0,0,0,0,0,0,0,0,1,-1],#[0,-1,0,1,0,-1,0,1,0,1],#[1,1,-1,-1,1,1,-1,-1,1,-2]]
 den := 1
 pd := by decide
 symm := by decide +kernel
 inv := by decide +kernel
 W := ar 10 5 #[#[1,-1,1,-1,-1],#[-1,0,0,0,-1],#[0,1,-1,1,1],#[0,-1,0,0,1],#[0,0,1,-1,-1],#[0,0,-1,0,-1],#[0,0,0,1,1],#[0,0,0,-1,1],#[0,0,0,0,-1],#[0,0,0,0,2]]
 d := vals 5 #[2,2,2,2,2]
 positive := by decide +kernel
 gram := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def M : Array ℕ := #[0,512,2,514,4,8,520,16,32,64,576,128,256,768,258,522,832]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def zero : Array ℕ := #[131070,114689,10529,4753,39849,10517,1,6937,10421,6297,1,74677,665,2341,98307,16403,18435]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def one : Array ℕ := #[0,384,16,0,16388,128,0,32802,66050,256,0,20480,2048,0,2064,128,256]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def both : Array ℕ := #[131070,115073,10545,4753,56237,10645,1,39739,76471,6553,1,95157,2713,2341,100371,16531,18691]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def rows : Array (List ℕ) := #[[],[],[],[0,9,10],[],[],[],[0,1,2,10,9],[],[],[],[0,1,2,3,4,10,9],[],[0,8,7,6,5,10,9],[],[],[],[0,8,7,10,9],[],[],[],[],[],[0,1,2,10,9],[],[],[],[0,1,2,3,4,10,9],[],[0,8,7,6,5,10,9],[],[0,1,2,3,4,10,9],[],[0,8,7,6,5,10,9],[],[],[],[0,8,7,10,9]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bad : Array (List ℕ) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0,1,11,10,9],[],[0,1,11,10,9],[],[],[],[0,1,2,3,11,10,9],[],[0,1,2,3,11,10,9],[],[],[],[],[],[0,8,7,6,11,10,9],[],[0,8,7,6,11,10,9],[],[],[],[0,8,11,10,9],[],[0,8,11,10,9],[],[0,1,11,10,9],[],[0,1,2,3,11,10,9],[],[0,8,7,6,11,10,9],[],[],[],[0,1,10,11,9],[],[],[],[0,1,10,11,9],[],[],[],[1,2,3,11,10],[],[0,1,10,11,9],[],[],[],[1,2,3,4,5,11,10],[],[0,1,10,11,6,7,8],[],[0,1,10,11,6,7,8],[],[],[],[0,1,10,11,8],[],[0,1,10,11,8],[],[0,1,10,11,8],[],[0,1,10,11,9],[],[0,1,10,11,6,7,8],[],[],[],[0,1,10,11,9],[],[0,1,11,10,9],[],[],[],[],[],[0,1,2,3,11,10,9],[],[0,1,2,3,11,10,9],[],[],[],[1,2,3,4,5,11,10],[],[0,1,10,11,6,7,8],[],[0,1,10,11,6,7,8],[],[],[],[0,1,10,11,8],[],[0,1,10,11,8],[],[0,1,10,11,8],[],[0,1,2,3,11,10,9],[],[0,1,10,11,6,7,8],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2,3,4,11,10],[],[],[],[2,3,4,5,6,11,10],[],[2,3,4,5,6,11,10],[],[0,1,2,10,11,7,8],[],[],[],[],[],[],[],[],[],[2,3,4,5,6,11,10],[],[],[],[0,1,2,3,10,11,9],[],[1,2,3,10,11],[],[0,1,2,3,10,11,9],[],[],[],[],[],[0,1,2,3,10,11,9],[],[],[],[3,4,5,11,10],[],[],[],[0,1,2,3,10,11,9],[],[3,4,5,6,7,11,10],[],[0,1,2,3,10,11,8],[],[0,1,2,3,10,11,8],[],[0,1,2,3,10,11,8],[],[0,1,2,3,10,11,9],[],[0,1,2,3,10,11,8],[],[],[],[0,1,2,3,10,11,9],[],[0,1,11,10,9],[],[0,1,2,3,10,11,9],[],[],[],[0,1,2,3,11,10,9],[],[],[],[],[],[3,4,5,11,10],[],[0,8,7,6,11,10,9],[3,4,5,6,11,9,10],[0,1,2,3,10,11,9],[],[3,4,5,6,7,11,10],[],[0,1,2,3,10,11,8],[],[0,1,2,3,10,11,8],[],[0,1,2,3,10,11,8],[],[0,1,2,3,10,11,9],[3,4,5,6,11,9,10],[0,1,2,3,10,11,8],[],[],[],[],[],[],[],[],[],[2,3,4,10,11],[],[],[],[],[],[],[],[],[],[4,5,6,11,10],[],[4,5,6,11,10],[],[],[],[4,5,6,7,8,11,10],[],[4,5,6,7,8,11,10],[],[4,5,6,7,8,11,10],[],[],[],[4,5,6,7,8,11,10],[],[],[],[],[],[1,2,3,4,5,10,11],[],[1,2,3,4,5,10,11],[],[],[],[3,4,5,10,11],[],[3,4,5,10,11],[],[],[],[],[],[],[],[],[],[5,6,7,11,10],[],[],[],[],[],[1,2,3,4,5,10,11],[],[1,2,3,4,5,10,11],[],[],[],[],[],[0,8,7,6,10,11,9],[],[0,1,11,10,6,7,8],[],[0,1,11,10,6,7,8],[],[2,3,4,5,6,10,11],[],[],[],[0,8,7,6,10,11,9],[],[4,5,6,10,11],[],[],[],[],[],[0,8,7,6,10,11,9],[],[],[],[6,7,8,11,10],[],[0,8,7,6,10,11,9],[],[0,1,11,10,6,7,8],[],[0,1,11,10,6,7,8],[],[0,8,7,6,10,11,9],[],[],[],[0,8,7,6,10,11,9],[],[0,1,11,10,6,7,8],[],[0,1,11,10,6,7,8],[],[2,3,4,5,6,10,11],[],[0,1,2,3,11,10,9],[3,4,5,6,10,9,11],[0,1,2,3,11,10,9],[],[4,5,6,10,11],[],[],[],[0,8,7,6,11,10,9],[],[],[],[],[],[0,8,11,10,9],[],[0,8,7,6,10,11,9],[],[0,1,11,10,6,7,8],[3,4,5,6,10,9,11],[0,1,2,3,11,10,9],[],[0,8,7,6,10,11,9],[],[],[],[],[],[],[],[],[],[0,1,2,11,10,7,8],[],[3,4,5,6,7,10,11],[],[3,4,5,6,7,10,11],[],[],[],[5,6,7,10,11],[],[],[],[],[],[],[],[],[],[],[],[],[],[3,4,5,6,7,10,11],[],[],[],[],[],[0,8,10,11,9],[],[0,1,11,10,8],[],[0,1,11,10,8],[],[],[],[0,1,2,3,11,10,8],[],[0,1,2,3,11,10,8],[],[4,5,6,7,8,10,11],[],[],[],[6,7,8,10,11],[],[0,8,10,11,9],[],[],[],[],[],[0,8,10,11,9],[],[0,1,11,10,8],[],[0,1,2,3,11,10,8],[],[0,8,10,11,9],[],[],[],[0,8,10,11,9],[],[0,1,11,10,8],[],[0,1,11,10,8],[],[],[],[0,1,2,3,11,10,8],[],[0,1,2,3,11,10,8],[],[4,5,6,7,8,10,11],[],[],[],[0,8,7,6,11,10,9],[],[0,8,7,6,11,10,9],[],[],[],[0,8,11,10,9],[],[],[],[0,1,11,10,8],[],[0,1,2,3,11,10,8],[],[0,8,7,6,11,10,9],[],[],[],[0,1,10,11,9],[],[0,1,11,10,8],[],[0,1,10,11,9],[],[],[],[0,1,2,3,11,10,8],[],[0,1,2,3,11,10,8],[],[4,5,6,7,8,10,11],[],[1,2,3,4,5,11,10],[],[0,1,10,11,6,7,8],[],[0,1,10,11,6,7,8],[],[],[],[0,1,10,11,8],[],[0,1,10,11,8],[],[],[],[0,1,2,3,11,10,8],[],[0,1,10,11,6,7,8],[],[],[],[0,1,2,3,10,11,9],[],[0,1,11,10,9],[],[0,1,2,3,10,11,9],[],[],[],[0,1,2,3,11,10,9],[],[0,1,2,3,10,11,9],[],[],[],[1,2,3,4,5,11,10],[],[0,1,10,11,6,7,8],[3,4,5,6,11,9,10],[0,1,2,3,10,11,9],[],[3,4,5,6,7,11,10],[],[0,1,2,3,10,11,8],[],[0,1,2,3,10,11,8],[],[0,1,2,3,10,11,8],[],[],[3,4,5,6,11,9,10],[0,1,2,3,10,11,8],[],[],[],[0,8,7,6,10,11,9],[],[0,1,11,10,6,7,8],[],[0,1,11,10,6,7,8],[],[2,3,4,5,6,10,11],[],[0,1,2,3,11,10,8],[3,4,5,6,10,9,11],[0,1,2,3,11,10,8],[],[4,5,6,7,8,10,11],[],[],[],[0,8,7,6,11,10,9],[],[0,8,7,6,10,11,9],[],[],[],[0,8,11,10,9],[],[0,8,7,6,10,11,9],[],[0,1,11,10,6,7,8],[3,4,5,6,10,9,11],[0,1,2,3,11,10,8],[],[]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def roots : Array ℕ := #[387,32899,49155,81923,65795,2357,2481,4761,2961,6801,32913,18449,49169,65,1025,10533,67841,83969]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cn : Array CliqueCover29.Node := #[{mask:=387,root:=some 0,pivot:=0,child:=#[]},{mask:=32899,root:=some 1,pivot:=0,child:=#[]},{mask:=33155,root:=none,pivot:=8,child:=#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]},{mask:=49155,root:=some 2,pivot:=0,child:=#[]},{mask:=81923,root:=some 3,pivot:=0,child:=#[]},{mask:=114691,root:=none,pivot:=15,child:=#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,4]},{mask:=65795,root:=some 4,pivot:=0,child:=#[]},{mask:=82179,root:=none,pivot:=8,child:=#[0,0,0,0,0,0,0,0,6,0,0,0,0,0,4,0,0]},{mask:=115075,root:=none,pivot:=7,child:=#[0,0,0,0,0,0,0,2,0,0,0,0,0,0,5,0,7]},{mask:=2357,root:=some 5,pivot:=0,child:=#[]},{mask:=2481,root:=some 6,pivot:=0,child:=#[]},{mask:=4761,root:=some 7,pivot:=0,child:=#[]},{mask:=2961,root:=some 8,pivot:=0,child:=#[]},{mask:=6801,root:=some 9,pivot:=0,child:=#[]},{mask:=7057,root:=none,pivot:=8,child:=#[0,0,0,0,0,0,0,0,12,0,0,0,13,0,0,0,0]},{mask:=7065,root:=none,pivot:=11,child:=#[0,0,0,11,0,0,0,0,0,0,0,14,0,0,0,0,0]},{mask:=32913,root:=some 10,pivot:=0,child:=#[]},{mask:=39865,root:=none,pivot:=9,child:=#[0,0,0,0,0,10,0,0,0,15,0,0,0,0,0,16,0]},{mask:=18449,root:=some 11,pivot:=0,child:=#[]},{mask:=49169,root:=some 12,pivot:=0,child:=#[]},{mask:=51217,root:=none,pivot:=11,child:=#[0,0,0,0,0,0,0,0,0,0,0,18,0,0,0,19,0]},{mask:=56253,root:=none,pivot:=7,child:=#[0,0,9,0,0,0,0,17,0,0,0,0,0,0,20,0,0]},{mask:=65,root:=some 13,pivot:=0,child:=#[]},{mask:=1025,root:=some 14,pivot:=0,child:=#[]},{mask:=10533,root:=some 15,pivot:=0,child:=#[]},{mask:=67841,root:=some 16,pivot:=0,child:=#[]},{mask:=83969,root:=some 17,pivot:=0,child:=#[]},{mask:=84225,root:=none,pivot:=8,child:=#[0,0,0,0,0,0,0,0,25,0,0,0,0,0,26,0,0]},{mask:=84227,root:=none,pivot:=1,child:=#[0,7,0,0,0,0,0,0,0,0,0,27,0,0,0,0,0]},{mask:=131071,root:=none,pivot:=4,child:=#[0,8,0,0,21,0,22,0,0,0,23,0,0,24,0,0,28]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def upper : Array ℕ := #[770,50343941,16394,33652756,131112,262224,68681888,2097472,96469121,110176257,0,393728,16386,514,16781316,131080,520,33589264,67635232,262208,576,20971648,2097408,768,2113794,131594,262976]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def trees : Array (OddMapTree29.Node 27) := #[{mask:=397311,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,4,0,3,0,0,0,0,0,4,2,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=33689599,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=50335743,upper:=upper,colors:=some #[0,1,0,1,0,4,3,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=83890175,upper:=upper,colors:=some #[0,1,0,4,3,2,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=67375103,upper:=upper,colors:=some #[0,1,2,3,4,0,1,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=2414591,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=2541567,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,0,1,0,0,1,0,0,0,2,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=4876287,upper:=upper,colors:=some #[0,1,0,1,0,4,3,2,1,1,0,0,0,0,1,0,0,1,0,2,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=3033087,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,0,1,0,0,1,0,1,0,2,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=6965247,upper:=upper,colors:=some #[0,1,0,4,3,2,1,0,1,1,0,0,0,0,1,0,0,2,0,0,0,1,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=33703935,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=18892799,upper:=upper,colors:=some #[0,1,0,1,2,3,4,0,1,1,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=50350079,upper:=upper,colors:=some #[0,1,0,1,0,4,3,2,1,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=67583,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=1050623,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,4,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=10786815,upper:=upper,colors:=some #[0,1,0,1,2,3,4,0,1,1,0,0,0,0,0,0,0,0,2,0,0,1,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=69470207,upper:=upper,colors:=some #[0,1,2,3,4,0,1,0,1,1,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=85985279,upper:=upper,colors:=some #[0,1,0,4,3,2,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ix : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bins : Array (Array ℕ) := #[#[133821461,42,262208,2176,131840],#[134085653,131626,64,128,256],#[134216725,778,128,64,32],#[134216837,834,32,16,8],#[133954721,262978,4,8,16],#[132103189,16938,2097216,128,256],#[131972117,148010,2097216,128,256],#[133544981,148234,524416,64,32],#[131447829,672298,2097216,128,256],#[131972229,2114370,131104,16,8],#[134069269,148010,64,128,256],#[132103301,2114314,16,32,64],#[134200341,17162,128,64,32],#[134216725,554,64,128,256],#[133168149,42,64,1048704,768],#[131857541,2097930,262160,32,64],#[131857569,2360130,4,8,16],#[132119685,2097986,32,16,8]]
end OddAFast9_129
end

/- Module OddAFast9_129_rowCheck0 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck0 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+0),by omega⟩+2^9*h.val) (rows[(j.val+0)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck1 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+1),by omega⟩+2^9*h.val) (rows[(j.val+1)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck2 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+2),by omega⟩+2^9*h.val) (rows[(j.val+2)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck3 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+3),by omega⟩+2^9*h.val) (rows[(j.val+3)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck4 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+4),by omega⟩+2^9*h.val) (rows[(j.val+4)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck5 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+5),by omega⟩+2^9*h.val) (rows[(j.val+5)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck6 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+6),by omega⟩+2^9*h.val) (rows[(j.val+6)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck7 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+7),by omega⟩+2^9*h.val) (rows[(j.val+7)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck8 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+8),by omega⟩+2^9*h.val) (rows[(j.val+8)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck9 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+9),by omega⟩+2^9*h.val) (rows[(j.val+9)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck10 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+10),by omega⟩+2^9*h.val) (rows[(j.val+10)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck11 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+11),by omega⟩+2^9*h.val) (rows[(j.val+11)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck12 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+12),by omega⟩+2^9*h.val) (rows[(j.val+12)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck13 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+13),by omega⟩+2^9*h.val) (rows[(j.val+13)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck14 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+14),by omega⟩+2^9*h.val) (rows[(j.val+14)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck15 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+15),by omega⟩+2^9*h.val) (rows[(j.val+15)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck16 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+16),by omega⟩+2^9*h.val) (rows[(j.val+16)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck17 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+17),by omega⟩+2^9*h.val) (rows[(j.val+17)*2+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck18 : ∀j : Fin 1, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨(j.val+18),by omega⟩+2^9*h.val) (rows[(j.val+18)*2+h.val]?.getD []) := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129_pairCheck0 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck0 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+0),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck1 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+1),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck2 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+2),by omega⟩ k b := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129_pairCheck1 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck3 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+3),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck4 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+4),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck5 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+5),by omega⟩ k b := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129_pairCheck2 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck6 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+6),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck7 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+7),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck8 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+8),by omega⟩ k b := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129_pairCheck3 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck9 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+9),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck10 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+10),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck11 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+11),by omega⟩ k b := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129_pairCheck4 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck12 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+12),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck13 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+13),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck14 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+14),by omega⟩ k b := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129_pairCheck5 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck15 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+15),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck16 : ∀j : Fin 1, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨(j.val+16),by omega⟩ k b := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129_cliqueCheckFast0 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast0 : ∀j : Fin 6, FastClique 17 both roots cn (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast6 : ∀j : Fin 6, FastClique 17 both roots cn (j.val+6) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast12 : ∀j : Fin 6, FastClique 17 both roots cn (j.val+12) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast18 : ∀j : Fin 6, FastClique 17 both roots cn (j.val+18) := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129_cliqueCheckFast1 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast24 : ∀j : Fin 6, FastClique 17 both roots cn (j.val+24) := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129_treeCheckFast0 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast0 : ∀j : Fin 3, FastMap (g:=9) (required 10 17) (fixed 10 17 A M zero one) trees bins (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast3 : ∀j : Fin 3, FastMap (g:=9) (required 10 17) (fixed 10 17 A M zero one) trees bins (j.val+3) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast6 : ∀j : Fin 3, FastMap (g:=9) (required 10 17) (fixed 10 17 A M zero one) trees bins (j.val+6) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast9 : ∀j : Fin 3, FastMap (g:=9) (required 10 17) (fixed 10 17 A M zero one) trees bins (j.val+9) := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129_treeCheckFast1 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast12 : ∀j : Fin 3, FastMap (g:=9) (required 10 17) (fixed 10 17 A M zero one) trees bins (j.val+12) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast15 : ∀j : Fin 3, FastMap (g:=9) (required 10 17) (fixed 10 17 A M zero one) trees bins (j.val+15) := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129_rootCheckFast0 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheckFast0 : ∀j : Fin 12, FastRoot 10 17 roots ix upper trees ⟨(j.val+0),by rw[show roots.size=18 by decide];omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheckFast12 : ∀j : Fin 6, FastRoot 10 17 roots ix upper trees ⟨(j.val+12),by rw[show roots.size=18 by decide];omega⟩ := by decide +kernel
end OddAFast9_129
end

/- Module OddAFast9_129 -/
section
namespace OddAFast9_129
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck : ∀j : Fin 19, ∀h:Fin 2,SmallRow 10 5 9 17 cert M (external 19 OddMask929.M ⟨j.val,by omega⟩+2^9*h.val) (rows[j.val*2+h.val]?.getD []) := by
 intro j
 by_cases h0 : j.val < 1
 · have z := rowCheck0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h1 : j.val < 2
 · have z := rowCheck1 ⟨j.val-1,by omega⟩
   have eq : j.val-1+1=j.val := by omega
   simpa only[eq] using z
 by_cases h2 : j.val < 3
 · have z := rowCheck2 ⟨j.val-2,by omega⟩
   have eq : j.val-2+2=j.val := by omega
   simpa only[eq] using z
 by_cases h3 : j.val < 4
 · have z := rowCheck3 ⟨j.val-3,by omega⟩
   have eq : j.val-3+3=j.val := by omega
   simpa only[eq] using z
 by_cases h4 : j.val < 5
 · have z := rowCheck4 ⟨j.val-4,by omega⟩
   have eq : j.val-4+4=j.val := by omega
   simpa only[eq] using z
 by_cases h5 : j.val < 6
 · have z := rowCheck5 ⟨j.val-5,by omega⟩
   have eq : j.val-5+5=j.val := by omega
   simpa only[eq] using z
 by_cases h6 : j.val < 7
 · have z := rowCheck6 ⟨j.val-6,by omega⟩
   have eq : j.val-6+6=j.val := by omega
   simpa only[eq] using z
 by_cases h7 : j.val < 8
 · have z := rowCheck7 ⟨j.val-7,by omega⟩
   have eq : j.val-7+7=j.val := by omega
   simpa only[eq] using z
 by_cases h8 : j.val < 9
 · have z := rowCheck8 ⟨j.val-8,by omega⟩
   have eq : j.val-8+8=j.val := by omega
   simpa only[eq] using z
 by_cases h9 : j.val < 10
 · have z := rowCheck9 ⟨j.val-9,by omega⟩
   have eq : j.val-9+9=j.val := by omega
   simpa only[eq] using z
 by_cases h10 : j.val < 11
 · have z := rowCheck10 ⟨j.val-10,by omega⟩
   have eq : j.val-10+10=j.val := by omega
   simpa only[eq] using z
 by_cases h11 : j.val < 12
 · have z := rowCheck11 ⟨j.val-11,by omega⟩
   have eq : j.val-11+11=j.val := by omega
   simpa only[eq] using z
 by_cases h12 : j.val < 13
 · have z := rowCheck12 ⟨j.val-12,by omega⟩
   have eq : j.val-12+12=j.val := by omega
   simpa only[eq] using z
 by_cases h13 : j.val < 14
 · have z := rowCheck13 ⟨j.val-13,by omega⟩
   have eq : j.val-13+13=j.val := by omega
   simpa only[eq] using z
 by_cases h14 : j.val < 15
 · have z := rowCheck14 ⟨j.val-14,by omega⟩
   have eq : j.val-14+14=j.val := by omega
   simpa only[eq] using z
 by_cases h15 : j.val < 16
 · have z := rowCheck15 ⟨j.val-15,by omega⟩
   have eq : j.val-15+15=j.val := by omega
   simpa only[eq] using z
 by_cases h16 : j.val < 17
 · have z := rowCheck16 ⟨j.val-16,by omega⟩
   have eq : j.val-16+16=j.val := by omega
   simpa only[eq] using z
 by_cases h17 : j.val < 18
 · have z := rowCheck17 ⟨j.val-17,by omega⟩
   have eq : j.val-17+17=j.val := by omega
   simpa only[eq] using z
 have z := rowCheck18 ⟨j.val-18,by omega⟩
 have eq : j.val-18+18=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck : ∀j : Fin 17, ∀k:Fin 17,∀b:Bool,PairOK 10 5 9 17 cert M zero one bad ⟨j.val,by omega⟩ k b := by
 intro j
 by_cases h0 : j.val < 1
 · have z := pairCheck0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h1 : j.val < 2
 · have z := pairCheck1 ⟨j.val-1,by omega⟩
   have eq : j.val-1+1=j.val := by omega
   simpa only[eq] using z
 by_cases h2 : j.val < 3
 · have z := pairCheck2 ⟨j.val-2,by omega⟩
   have eq : j.val-2+2=j.val := by omega
   simpa only[eq] using z
 by_cases h3 : j.val < 4
 · have z := pairCheck3 ⟨j.val-3,by omega⟩
   have eq : j.val-3+3=j.val := by omega
   simpa only[eq] using z
 by_cases h4 : j.val < 5
 · have z := pairCheck4 ⟨j.val-4,by omega⟩
   have eq : j.val-4+4=j.val := by omega
   simpa only[eq] using z
 by_cases h5 : j.val < 6
 · have z := pairCheck5 ⟨j.val-5,by omega⟩
   have eq : j.val-5+5=j.val := by omega
   simpa only[eq] using z
 by_cases h6 : j.val < 7
 · have z := pairCheck6 ⟨j.val-6,by omega⟩
   have eq : j.val-6+6=j.val := by omega
   simpa only[eq] using z
 by_cases h7 : j.val < 8
 · have z := pairCheck7 ⟨j.val-7,by omega⟩
   have eq : j.val-7+7=j.val := by omega
   simpa only[eq] using z
 by_cases h8 : j.val < 9
 · have z := pairCheck8 ⟨j.val-8,by omega⟩
   have eq : j.val-8+8=j.val := by omega
   simpa only[eq] using z
 by_cases h9 : j.val < 10
 · have z := pairCheck9 ⟨j.val-9,by omega⟩
   have eq : j.val-9+9=j.val := by omega
   simpa only[eq] using z
 by_cases h10 : j.val < 11
 · have z := pairCheck10 ⟨j.val-10,by omega⟩
   have eq : j.val-10+10=j.val := by omega
   simpa only[eq] using z
 by_cases h11 : j.val < 12
 · have z := pairCheck11 ⟨j.val-11,by omega⟩
   have eq : j.val-11+11=j.val := by omega
   simpa only[eq] using z
 by_cases h12 : j.val < 13
 · have z := pairCheck12 ⟨j.val-12,by omega⟩
   have eq : j.val-12+12=j.val := by omega
   simpa only[eq] using z
 by_cases h13 : j.val < 14
 · have z := pairCheck13 ⟨j.val-13,by omega⟩
   have eq : j.val-13+13=j.val := by omega
   simpa only[eq] using z
 by_cases h14 : j.val < 15
 · have z := pairCheck14 ⟨j.val-14,by omega⟩
   have eq : j.val-14+14=j.val := by omega
   simpa only[eq] using z
 by_cases h15 : j.val < 16
 · have z := pairCheck15 ⟨j.val-15,by omega⟩
   have eq : j.val-15+15=j.val := by omega
   simpa only[eq] using z
 have z := pairCheck16 ⟨j.val-16,by omega⟩
 have eq : j.val-16+16=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast : ∀j : Fin 30, FastClique 17 both roots cn j.val := by
 intro j
 by_cases h0 : j.val < 6
 · have z := cliqueCheckFast0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h6 : j.val < 12
 · have z := cliqueCheckFast6 ⟨j.val-6,by omega⟩
   have eq : j.val-6+6=j.val := by omega
   simpa only[eq] using z
 by_cases h12 : j.val < 18
 · have z := cliqueCheckFast12 ⟨j.val-12,by omega⟩
   have eq : j.val-12+12=j.val := by omega
   simpa only[eq] using z
 by_cases h18 : j.val < 24
 · have z := cliqueCheckFast18 ⟨j.val-18,by omega⟩
   have eq : j.val-18+18=j.val := by omega
   simpa only[eq] using z
 have z := cliqueCheckFast24 ⟨j.val-24,by omega⟩
 have eq : j.val-24+24=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast : ∀j : Fin 18, FastMap (g:=9) (required 10 17) (fixed 10 17 A M zero one) trees bins j.val := by
 intro j
 by_cases h0 : j.val < 3
 · have z := treeCheckFast0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h3 : j.val < 6
 · have z := treeCheckFast3 ⟨j.val-3,by omega⟩
   have eq : j.val-3+3=j.val := by omega
   simpa only[eq] using z
 by_cases h6 : j.val < 9
 · have z := treeCheckFast6 ⟨j.val-6,by omega⟩
   have eq : j.val-6+6=j.val := by omega
   simpa only[eq] using z
 by_cases h9 : j.val < 12
 · have z := treeCheckFast9 ⟨j.val-9,by omega⟩
   have eq : j.val-9+9=j.val := by omega
   simpa only[eq] using z
 by_cases h12 : j.val < 15
 · have z := treeCheckFast12 ⟨j.val-12,by omega⟩
   have eq : j.val-12+12=j.val := by omega
   simpa only[eq] using z
 have z := treeCheckFast15 ⟨j.val-15,by omega⟩
 have eq : j.val-15+15=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheckFast : ∀j : Fin 18, FastRoot 10 17 roots ix upper trees ⟨j.val,by rw[show roots.size=18 by decide];omega⟩ := by
 intro j
 by_cases h0 : j.val < 12
 · have z := rootCheckFast0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 have z := rootCheckFast12 ⟨j.val-12,by omega⟩
 have eq : j.val-12+12=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem prefixCheck : ∀i j:Fin 9,raw 10 A ⟨i.val,by omega⟩ ⟨j.val,by omega⟩=raw 9 OddMask929.A i j:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hom {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](e:Fin 10→V)(be:fits G e (raw 10 A))
 (min:∀k,OddLength G k → 9 ≤ k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5):
 ∃f:V→Fin 5,∀u v,G.Adj u v → (f v=f u+1∨f u=f v+1):=by
 have cp:fits G (cycleFront (show 9≤10 by omega) e) (raw 9 OddMask929.A):=by
  intro i j
  exact (be _ _).trans (by rw[prefixCheck])
 have rowCov:=restrictedRows G cert e be (by omega) cp min cap OddMask929.M M OddMask929.bad rows OddMask929.maskCheck rowCheck
 have co:∀k:Fin cn.size,CliqueCover29.valid 17 both roots cn k.val:=fun k=> fastCliqueSound 17 both roots cn k.val (cliqueCheckFast k)
 have tr:∀k:Fin trees.size,OddMapTree29.Valid (g:=9) (required 10 17) (fixed 10 17 A M zero one) trees k.val:=fun k=>fastMapSound (required 10 17) (fixed 10 17 A M zero one) trees bins k.val (treeCheckFast k)
 have ro:∀k:Fin roots.size,RootOK 10 17 A M one roots ix trees k:=fun k=>fastRootSound 10 17 A M one roots ix upper trees k (by decide +kernel) (rootCheckFast k)
 exact finishFast G cert (by omega) e be min cap M zero one both bad rowCov (by decide +kernel) (by unfold Function.Injective;decide +kernel) pairCheck (by decide +kernel) (by decide +kernel) (by decide +kernel) roots cn co 29 (by decide +kernel) (by decide +kernel) trees ix tr ro
end OddAFast9_129
end

/- Module OddAFast9_229Data -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def A : Array ℕ := #[258,5,10,20,40,80,160,320,129,1024,512]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cert : Cert 11 5 A where
 D := ar 11 11 #[#[1,1,-1,-1,1,1,-1,-1,1,0,0],#[1,1,1,-1,-1,1,1,-1,-1,0,0],#[-1,1,1,1,-1,-1,1,1,-1,0,0],#[-1,-1,1,1,1,-1,-1,1,1,0,0],#[1,-1,-1,1,1,1,-1,-1,1,0,0],#[1,1,-1,-1,1,1,1,-1,-1,0,0],#[-1,1,1,-1,-1,1,1,1,-1,0,0],#[-1,-1,1,1,-1,-1,1,1,1,0,0],#[1,-1,-1,1,1,-1,-1,1,1,0,0],#[0,0,0,0,0,0,0,0,0,0,2],#[0,0,0,0,0,0,0,0,0,2,0]]
 den := 2
 pd := by decide
 symm := by decide +kernel
 inv := by decide +kernel
 W := ar 11 5 #[#[1,-1,1,-1,0],#[-1,0,0,0,0],#[0,1,-1,1,0],#[0,-1,0,0,0],#[0,0,1,-1,0],#[0,0,-1,0,0],#[0,0,0,1,0],#[0,0,0,-1,0],#[0,0,0,0,0],#[0,0,0,0,1],#[0,0,0,0,-1]]
 d := vals 5 #[2,2,2,2,2]
 positive := by decide +kernel
 gram := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def M : Array ℕ := #[0,770,1282,517,1029,522,1034,532,1044,552,1064,592,1104,672,1184,832,1344,641,1153]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def zero : Array ℕ := #[524286,32801,65601,131201,262401,515,1029,2057,4113,8225,16449,32897,65793,131585,263169,2051,4101,8201,16401]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def one : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def both : Array ℕ := #[524286,32801,65601,131201,262401,515,1029,2057,4113,8225,16449,32897,65793,131585,263169,2051,4101,8201,16401]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def rows : Array (List ℕ) := #[[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11],[],[],[],[9,10,11]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bad : Array (List ℕ) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0,1,11,9,10,12,8],[0,1,11,9,10,12,8],[0,1,2,12,9,11,8],[0,1,2,12,9,11,8],[],[],[],[0,1,2,3,12,11,8],[0,1,12,10,9,11,8],[0,1,2,3,12,11,8],[0,1,2,12,9,11,8],[0,1,2,12,9,11,8],[],[4,5,6,7,8,11,12],[5,6,7,8,11,9,12],[0,1,2,3,12,11,8],[1,2,3,12,10,9,11],[0,1,2,3,12,11,8],[1,2,3,4,12,9,11],[0,1,11,12,6,7,8],[6,7,8,11,9,10,12],[0,1,11,12,6,7,8],[0,1,11,9,12,7,8],[0,1,11,9,12,7,8],[],[1,2,3,4,5,12,11],[],[0,1,11,12,6,7,8],[0,1,11,9,10,12,8],[0,1,11,9,10,12,8],[0,1,11,9,12],[0,1,11,9,12],[],[],[],[],[0,1,11,10,9,12,8],[0,1,11,10,9,12,8],[],[],[],[],[0,1,2,12,10,11,8],[0,1,2,12,10,11,8],[0,1,12,9,10,11,8],[0,1,2,3,12,11,8],[],[0,1,2,3,12,11,8],[],[4,5,6,7,8,11,12],[0,1,2,12,10,11,8],[0,1,2,12,10,11,8],[1,2,3,12,9,10,11],[0,1,2,3,12,11,8],[5,6,7,8,11,10,12],[0,1,2,3,12,11,8],[6,7,8,11,10,9,12],[0,1,11,12,6,7,8],[1,2,3,4,12,10,11],[0,1,11,12,6,7,8],[],[1,2,3,4,5,12,11],[0,1,11,10,12,7,8],[0,1,11,10,12,7,8],[0,1,11,10,9,12,8],[0,1,11,10,9,12,8],[],[0,1,11,12,6,7,8],[],[],[0,1,11,10,12],[0,1,11,10,12],[],[],[0,1,2,11,9,12,8],[0,1,2,11,9,12,8],[],[],[],[],[0,1,2,11,9,10,12],[0,1,2,11,9,10,12],[0,1,2,3,12,9,11],[0,1,2,3,12,9,11],[],[],[],[0,1,2,3,4,12,11],[0,1,2,12,10,9,11],[0,1,2,3,4,12,11],[0,1,2,3,12,9,11],[0,1,2,3,12,9,11],[],[0,8,7,6,5,12,11],[0,8,7,6,12,9,11],[0,1,2,3,4,12,11],[2,3,4,12,10,9,11],[0,1,2,3,4,12,11],[2,3,4,5,12,9,11],[0,1,2,11,12,7,8],[0,8,7,12,10,9,11],[0,1,2,11,12,7,8],[0,1,2,11,9,12,8],[0,1,2,11,9,12,8],[],[2,3,4,5,6,12,11],[],[0,1,2,11,12],[0,1,2,11,9,10,12],[0,1,2,11,9,10,12],[],[],[],[],[0,1,2,11,10,12,8],[0,1,2,11,10,12,8],[0,1,2,11,10,9,12],[0,1,2,11,10,9,12],[],[],[],[],[0,1,2,3,12,10,11],[0,1,2,3,12,10,11],[0,1,2,12,9,10,11],[0,1,2,3,4,12,11],[],[0,1,2,3,4,12,11],[],[0,8,7,6,5,12,11],[0,1,2,3,12,10,11],[0,1,2,3,12,10,11],[2,3,4,12,9,10,11],[0,1,2,3,4,12,11],[0,8,7,6,12,10,11],[0,1,2,3,4,12,11],[0,8,7,12,9,10,11],[0,1,2,11,12,7,8],[2,3,4,5,12,10,11],[0,1,2,11,12,7,8],[],[2,3,4,5,6,12,11],[0,1,2,11,10,12,8],[0,1,2,11,10,12,8],[0,1,2,11,10,9,12],[0,1,2,11,10,9,12],[],[0,1,2,11,12],[],[],[],[0,1,2,3,11,12,8],[0,1,11,9,10,12,8],[0,1,2,3,11,12,8],[0,1,2,3,11,9,12],[0,1,2,3,11,9,12],[],[],[],[],[1,2,3,11,9,10,12],[1,2,3,11,9,10,12],[1,2,3,4,12,9,11],[1,2,3,4,12,9,11],[],[],[],[1,2,3,4,5,12,11],[1,2,3,12,10,9,11],[1,2,3,4,5,12,11],[1,2,3,4,12,9,11],[0,1,11,12,6,7,8],[],[0,1,11,12,6,7,8],[0,1,11,9,12,7,8],[0,1,11,9,12,7,8],[3,4,5,12,10,9,11],[1,2,3,4,5,12,11],[3,4,5,6,12,9,11],[0,1,2,3,11,12,8],[0,1,11,9,10,12,8],[0,1,2,3,11,12,8],[0,1,2,3,11,9,12],[0,1,2,3,11,9,12],[],[3,4,5,6,7,12,11],[],[],[0,1,11,10,9,12,8],[0,1,2,3,11,12,8],[],[0,1,2,3,11,12,8],[],[],[0,1,2,3,11,10,12],[0,1,2,3,11,10,12],[1,2,3,11,10,9,12],[1,2,3,11,10,9,12],[],[],[],[],[1,2,3,4,12,10,11],[1,2,3,4,12,10,11],[1,2,3,12,9,10,11],[1,2,3,4,5,12,11],[],[1,2,3,4,5,12,11],[],[0,1,11,12,6,7,8],[1,2,3,4,12,10,11],[0,1,11,12,6,7,8],[3,4,5,12,9,10,11],[1,2,3,4,5,12,11],[0,1,11,10,12,7,8],[0,1,11,10,12,7,8],[0,1,11,10,9,12,8],[0,1,2,3,11,12,8],[3,4,5,6,12,10,11],[0,1,2,3,11,12,8],[],[3,4,5,6,7,12,11],[0,1,2,3,11,10,12],[0,1,2,3,11,10,12],[],[],[0,1,2,11,9,12,8],[0,1,2,11,9,12,8],[],[4,5,6,7,8,12,11],[],[0,1,2,3,4,11,12],[0,1,2,11,9,10,12],[0,1,2,3,4,11,12],[1,2,3,4,11,9,12],[1,2,3,4,11,9,12],[],[],[],[],[2,3,4,11,9,10,12],[2,3,4,11,9,10,12],[2,3,4,5,12,9,11],[2,3,4,5,12,9,11],[],[],[],[2,3,4,5,6,12,11],[2,3,4,12,10,9,11],[2,3,4,5,6,12,11],[2,3,4,5,12,9,11],[0,1,2,11,12,7,8],[],[0,1,2,11,12,7,8],[0,1,2,11,9,12,8],[0,1,2,11,9,12,8],[4,5,6,12,10,9,11],[2,3,4,5,6,12,11],[4,5,6,7,12,9,11],[0,1,2,3,4,11,12],[0,1,2,11,9,10,12],[0,1,2,3,4,11,12],[],[],[],[4,5,6,7,8,12,11],[0,1,2,11,10,12,8],[0,1,2,11,10,12,8],[0,1,2,11,10,9,12],[0,1,2,3,4,11,12],[],[0,1,2,3,4,11,12],[],[],[1,2,3,4,11,10,12],[1,2,3,4,11,10,12],[2,3,4,11,10,9,12],[2,3,4,11,10,9,12],[],[],[],[],[2,3,4,5,12,10,11],[2,3,4,5,12,10,11],[2,3,4,12,9,10,11],[2,3,4,5,6,12,11],[],[2,3,4,5,6,12,11],[],[0,1,2,11,12,7,8],[2,3,4,5,12,10,11],[0,1,2,11,12,7,8],[4,5,6,12,9,10,11],[2,3,4,5,6,12,11],[0,1,2,11,10,12,8],[0,1,2,11,10,12,8],[0,1,2,11,10,9,12],[0,1,2,3,4,11,12],[4,5,6,7,12,10,11],[0,1,2,3,4,11,12],[],[],[5,6,7,8,12,9,11],[0,1,2,3,11,12,8],[1,2,3,11,9,10,12],[0,1,2,3,11,12,8],[0,1,2,3,11,9,12],[0,1,2,3,11,9,12],[],[0,8,7,6,5,11,12],[],[1,2,3,4,5,11,12],[1,2,3,11,9,10,12],[1,2,3,4,5,11,12],[2,3,4,5,11,9,12],[2,3,4,5,11,9,12],[],[],[],[],[3,4,5,11,9,10,12],[3,4,5,11,9,10,12],[3,4,5,6,12,9,11],[3,4,5,6,12,9,11],[],[],[],[3,4,5,6,7,12,11],[3,4,5,12,10,9,11],[3,4,5,6,7,12,11],[3,4,5,6,12,9,11],[0,1,2,3,11,12,8],[],[0,1,2,3,11,12,8],[0,1,2,3,11,9,12],[0,1,2,3,11,9,12],[5,6,7,12,10,9,11],[0,8,7,6,5,11,12],[],[],[1,2,3,11,10,9,12],[0,1,2,3,11,12,8],[5,6,7,8,12,10,11],[0,1,2,3,11,12,8],[],[0,8,7,6,5,11,12],[0,1,2,3,11,10,12],[0,1,2,3,11,10,12],[1,2,3,11,10,9,12],[1,2,3,4,5,11,12],[],[1,2,3,4,5,11,12],[],[],[2,3,4,5,11,10,12],[2,3,4,5,11,10,12],[3,4,5,11,10,9,12],[3,4,5,11,10,9,12],[],[],[],[],[3,4,5,6,12,10,11],[3,4,5,6,12,10,11],[3,4,5,12,9,10,11],[3,4,5,6,7,12,11],[],[3,4,5,6,7,12,11],[],[0,1,2,3,11,12,8],[3,4,5,6,12,10,11],[0,1,2,3,11,12,8],[5,6,7,12,9,10,11],[0,8,7,6,5,11,12],[0,1,2,3,11,10,12],[0,1,2,3,11,10,12],[],[],[1,2,3,4,11,9,12],[0,1,12,11,6,7,8],[6,7,8,12,10,9,11],[0,1,12,11,6,7,8],[0,8,7,6,11,9,12],[0,1,2,3,4,11,12],[2,3,4,11,9,10,12],[0,1,2,3,4,11,12],[1,2,3,4,11,9,12],[0,1,12,11,6,7,8],[],[0,1,12,11,6,7,8],[],[2,3,4,5,6,11,12],[2,3,4,11,9,10,12],[2,3,4,5,6,11,12],[3,4,5,6,11,9,12],[3,4,5,6,11,9,12],[],[],[],[],[4,5,6,11,9,10,12],[4,5,6,11,9,10,12],[4,5,6,7,12,9,11],[4,5,6,7,12,9,11],[],[],[],[4,5,6,7,8,12,11],[4,5,6,12,10,9,11],[4,5,6,7,8,12,11],[0,8,7,6,11,9,12],[0,1,2,3,4,11,12],[],[0,1,2,3,4,11,12],[],[],[6,7,8,12,9,10,11],[0,1,12,11,6,7,8],[1,2,3,4,11,10,12],[0,1,12,11,6,7,8],[2,3,4,11,10,9,12],[0,1,2,3,4,11,12],[0,8,7,6,11,10,12],[0,1,2,3,4,11,12],[],[0,1,12,11,6,7,8],[1,2,3,4,11,10,12],[0,1,12,11,6,7,8],[2,3,4,11,10,9,12],[2,3,4,5,6,11,12],[],[2,3,4,5,6,11,12],[],[],[3,4,5,6,11,10,12],[3,4,5,6,11,10,12],[4,5,6,11,10,9,12],[4,5,6,11,10,9,12],[],[],[],[],[4,5,6,7,12,10,11],[4,5,6,7,12,10,11],[4,5,6,12,9,10,11],[4,5,6,7,8,12,11],[],[4,5,6,7,8,12,11],[],[0,1,2,3,4,11,12],[0,8,7,6,11,10,12],[0,1,2,3,4,11,12],[],[],[0,1,12,9,11,7,8],[0,1,12,9,11,7,8],[],[1,2,3,4,5,11,12],[2,3,4,5,11,9,12],[0,1,2,12,11,7,8],[0,8,7,11,9,10,12],[0,1,2,12,11,7,8],[0,1,12,9,11,7,8],[0,1,12,9,11,7,8],[3,4,5,11,9,10,12],[1,2,3,4,5,11,12],[2,3,4,5,11,9,12],[0,1,2,12,11,7,8],[],[0,1,2,12,11,7,8],[],[3,4,5,6,7,11,12],[3,4,5,11,9,10,12],[3,4,5,6,7,11,12],[4,5,6,7,11,9,12],[4,5,6,7,11,9,12],[],[],[],[],[5,6,7,11,9,10,12],[5,6,7,11,9,10,12],[5,6,7,8,12,9,11],[5,6,7,8,12,9,11],[],[],[],[0,8,7,6,5,11,12],[0,8,7,11,9,10,12],[0,8,7,6,5,11,12],[],[],[],[1,2,3,4,5,11,12],[0,1,12,10,11,7,8],[0,1,12,10,11,7,8],[0,8,7,11,10,9,12],[0,1,2,12,11,7,8],[2,3,4,5,11,10,12],[0,1,2,12,11,7,8],[3,4,5,11,10,9,12],[1,2,3,4,5,11,12],[0,1,12,10,11,7,8],[0,1,12,10,11,7,8],[],[0,1,2,12,11,7,8],[2,3,4,5,11,10,12],[0,1,2,12,11,7,8],[3,4,5,11,10,9,12],[3,4,5,6,7,11,12],[],[3,4,5,6,7,11,12],[],[],[4,5,6,7,11,10,12],[4,5,6,7,11,10,12],[5,6,7,11,10,9,12],[5,6,7,11,10,9,12],[],[],[],[],[5,6,7,8,12,10,11],[5,6,7,8,12,10,11],[0,8,7,11,10,9,12],[0,8,7,6,5,11,12],[],[0,8,7,6,5,11,12],[],[],[],[0,1,12,11,6,7,8],[0,1,12,10,9,11,8],[0,1,12,10,9,11,8],[0,1,2,12,9,11,8],[0,1,2,12,9,11,8],[],[2,3,4,5,6,11,12],[3,4,5,6,11,9,12],[0,1,2,3,12,11,8],[0,1,12,10,9,11,8],[0,1,2,3,12,11,8],[0,1,2,12,9,11,8],[0,1,2,12,9,11,8],[4,5,6,11,9,10,12],[2,3,4,5,6,11,12],[3,4,5,6,11,9,12],[0,1,2,3,12,11,8],[],[0,1,2,3,12,11,8],[],[4,5,6,7,8,11,12],[4,5,6,11,9,10,12],[4,5,6,7,8,11,12],[5,6,7,8,11,9,12],[5,6,7,8,11,9,12],[],[],[],[],[6,7,8,11,9,10,12],[6,7,8,11,9,10,12],[0,8,7,6,11,9,12],[0,8,7,6,11,9,12],[],[],[],[],[0,1,12,9,10,11,8],[0,1,12,9,10,11,8],[],[0,1,12,11,6,7,8],[],[2,3,4,5,6,11,12],[0,1,2,12,10,11,8],[0,1,2,12,10,11,8],[0,1,12,9,10,11,8],[0,1,2,3,12,11,8],[3,4,5,6,11,10,12],[0,1,2,3,12,11,8],[4,5,6,11,10,9,12],[2,3,4,5,6,11,12],[0,1,2,12,10,11,8],[0,1,2,12,10,11,8],[],[0,1,2,3,12,11,8],[3,4,5,6,11,10,12],[0,1,2,3,12,11,8],[4,5,6,11,10,9,12],[4,5,6,7,8,11,12],[],[4,5,6,7,8,11,12],[],[],[5,6,7,8,11,10,12],[5,6,7,8,11,10,12],[6,7,8,11,10,9,12],[6,7,8,11,10,9,12],[],[],[],[],[0,8,7,6,11,10,12],[0,8,7,6,11,10,12],[],[],[0,1,12,9,11],[0,1,12,9,11],[],[],[],[0,1,2,12,11],[0,1,2,12,10,9,11],[0,1,2,12,10,9,11],[0,1,2,3,12,9,11],[0,1,2,3,12,9,11],[],[3,4,5,6,7,11,12],[4,5,6,7,11,9,12],[0,1,2,3,4,12,11],[0,1,2,12,10,9,11],[0,1,2,3,4,12,11],[0,1,2,3,12,9,11],[0,1,2,3,12,9,11],[5,6,7,11,9,10,12],[0,8,7,6,5,12,11],[0,8,7,6,12,9,11],[0,1,2,3,4,12,11],[],[0,1,2,3,4,12,11],[],[0,8,7,6,5,12,11],[0,8,7,12,10,9,11],[0,8,7,6,5,12,11],[0,8,7,6,12,9,11],[0,8,7,6,12,9,11],[],[],[],[],[0,8,7,11,9,10,12],[0,8,7,11,9,10,12],[],[],[],[],[0,1,12,10,11],[0,1,12,10,11],[0,1,2,12,9,10,11],[0,1,2,12,9,10,11],[],[0,1,2,12,11],[],[3,4,5,6,7,11,12],[0,1,2,3,12,10,11],[0,1,2,3,12,10,11],[0,1,2,12,9,10,11],[0,1,2,3,4,12,11],[4,5,6,7,11,10,12],[0,1,2,3,4,12,11],[5,6,7,11,10,9,12],[0,8,7,6,5,12,11],[0,1,2,3,12,10,11],[0,1,2,3,12,10,11],[],[0,1,2,3,4,12,11],[0,8,7,6,12,10,11],[0,1,2,3,4,12,11],[0,8,7,12,9,10,11],[0,8,7,6,5,12,11],[],[0,8,7,6,5,12,11],[],[],[0,8,7,6,12,10,11],[0,8,7,6,12,10,11],[0,8,7,11,10,9,12],[0,8,7,11,10,9,12],[],[]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def roots : Array ℕ := #[35,32771,69,65541,137,131081,273,262161,1089,2177,4353,545,8705,17409,34817,69633,139265,278529]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cn : Array CliqueCover29.Node := #[{mask:=35,root:=some 0,pivot:=0,child:=#[]},{mask:=32771,root:=some 1,pivot:=0,child:=#[]},{mask:=32803,root:=none,pivot:=5,child:=#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]},{mask:=69,root:=some 2,pivot:=0,child:=#[]},{mask:=65541,root:=some 3,pivot:=0,child:=#[]},{mask:=65605,root:=none,pivot:=6,child:=#[0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0]},{mask:=137,root:=some 4,pivot:=0,child:=#[]},{mask:=131081,root:=some 5,pivot:=0,child:=#[]},{mask:=131209,root:=none,pivot:=7,child:=#[0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,7,0]},{mask:=273,root:=some 6,pivot:=0,child:=#[]},{mask:=262161,root:=some 7,pivot:=0,child:=#[]},{mask:=262417,root:=none,pivot:=8,child:=#[0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0,0,10]},{mask:=1089,root:=some 8,pivot:=0,child:=#[]},{mask:=1093,root:=none,pivot:=2,child:=#[0,0,3,0,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0]},{mask:=2177,root:=some 9,pivot:=0,child:=#[]},{mask:=2185,root:=none,pivot:=3,child:=#[0,0,0,6,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0]},{mask:=4353,root:=some 10,pivot:=0,child:=#[]},{mask:=4369,root:=none,pivot:=4,child:=#[0,0,0,0,9,0,0,0,0,0,0,0,16,0,0,0,0,0,0]},{mask:=545,root:=some 11,pivot:=0,child:=#[]},{mask:=8705,root:=some 12,pivot:=0,child:=#[]},{mask:=8737,root:=none,pivot:=5,child:=#[0,0,0,0,0,18,0,0,0,0,0,0,0,19,0,0,0,0,0]},{mask:=17409,root:=some 13,pivot:=0,child:=#[]},{mask:=17473,root:=none,pivot:=6,child:=#[0,0,0,0,0,0,12,0,0,0,0,0,0,0,21,0,0,0,0]},{mask:=34817,root:=some 14,pivot:=0,child:=#[]},{mask:=34945,root:=none,pivot:=7,child:=#[0,0,0,0,0,0,0,14,0,0,0,0,0,0,0,23,0,0,0]},{mask:=69633,root:=some 15,pivot:=0,child:=#[]},{mask:=69889,root:=none,pivot:=8,child:=#[0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,25,0,0]},{mask:=139265,root:=some 16,pivot:=0,child:=#[]},{mask:=139777,root:=none,pivot:=9,child:=#[0,0,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,27,0]},{mask:=278529,root:=some 17,pivot:=0,child:=#[]},{mask:=279553,root:=none,pivot:=10,child:=#[0,0,0,0,0,0,0,0,0,0,21,0,0,0,0,0,0,0,29]},{mask:=69637,root:=none,pivot:=2,child:=#[0,0,4,0,0,0,0,0,0,0,0,0,25,0,0,0,0,0,0]},{mask:=139273,root:=none,pivot:=3,child:=#[0,0,0,7,0,0,0,0,0,0,0,0,0,27,0,0,0,0,0]},{mask:=278545,root:=none,pivot:=4,child:=#[0,0,0,0,10,0,0,0,0,0,0,0,0,0,29,0,0,0,0]},{mask:=524287,root:=none,pivot:=1,child:=#[0,2,5,8,11,0,13,15,17,20,22,24,26,28,30,0,31,32,33]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def upper : Array ℕ := #[805355778,208901,835594,3342356,13369384,53477456,213909664,855638336,201339009,357913600,715825664,0,770,1282,517,1029,522,1034,532,1044,552,1064,592,1104,672,1184,832,1344,641,1153]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def trees : Array (OddMapTree29.Node 30) := #[{mask:=73727,upper:=upper,colors:=some #[0,1,0,1,0,4,3,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=67117055,upper:=upper,colors:=some #[0,1,0,4,3,2,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=143359,upper:=upper,colors:=some #[0,1,0,1,0,4,3,2,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=134230015,upper:=upper,colors:=some #[0,1,0,4,3,2,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=282623,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,0,1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=268455935,upper:=upper,colors:=some #[0,1,0,1,2,3,4,0,1,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],cycle:=[],delV:=[],delE:=[]},{mask:=561151,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=536907775,upper:=upper,colors:=some #[0,1,0,1,2,3,4,0,1,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1],cycle:=[],delV:=[],delE:=[]},{mask:=2232319,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=4460543,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,0,1,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=8916991,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=1118207,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=17829887,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=35655679,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=71307263,upper:=upper,colors:=some #[0,4,3,2,1,0,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=142610431,upper:=upper,colors:=some #[0,4,3,2,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=285216767,upper:=upper,colors:=some #[0,1,2,3,4,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0],cycle:=[],delV:=[],delE:=[]},{mask:=570429439,upper:=upper,colors:=some #[0,1,2,3,4,0,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1],cycle:=[],delV:=[],delE:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ix : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bins : Array (Array ℕ) := #[#[1073740821,778,128,64,32],#[1073740933,834,32,16,8],#[1073740309,1290,128,64,32],#[1073740421,1346,32,16,8],#[1073461781,279594,64,128,256],#[805288581,268453130,16,32,64],#[1073183765,557610,64,128,256],#[536837253,536904458,16,32,64],#[1073740309,1066,64,128,256],#[1069283861,4457514,64,128,256],#[1064827925,8913450,64,128,256],#[1073740821,554,64,128,256],#[1056963605,554,16777280,128,256],#[1040185877,1066,33554496,128,256],#[1073740961,848,8,4,2],#[1073740449,1360,8,4,2],#[788527777,285214018,4,8,16],#[503315617,570426178,4,8,16]]
end OddAFast9_229
end

/- Module OddAFast9_229_rowCheck0 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck0 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+0),by omega⟩+2^9*h.val) (rows[(j.val+0)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck1 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+1),by omega⟩+2^9*h.val) (rows[(j.val+1)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck2 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+2),by omega⟩+2^9*h.val) (rows[(j.val+2)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck3 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+3),by omega⟩+2^9*h.val) (rows[(j.val+3)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck4 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+4),by omega⟩+2^9*h.val) (rows[(j.val+4)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck5 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+5),by omega⟩+2^9*h.val) (rows[(j.val+5)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck6 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+6),by omega⟩+2^9*h.val) (rows[(j.val+6)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck7 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+7),by omega⟩+2^9*h.val) (rows[(j.val+7)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck8 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+8),by omega⟩+2^9*h.val) (rows[(j.val+8)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck9 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+9),by omega⟩+2^9*h.val) (rows[(j.val+9)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck10 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+10),by omega⟩+2^9*h.val) (rows[(j.val+10)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck11 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+11),by omega⟩+2^9*h.val) (rows[(j.val+11)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck12 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+12),by omega⟩+2^9*h.val) (rows[(j.val+12)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck13 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+13),by omega⟩+2^9*h.val) (rows[(j.val+13)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck14 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+14),by omega⟩+2^9*h.val) (rows[(j.val+14)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck15 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+15),by omega⟩+2^9*h.val) (rows[(j.val+15)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck16 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+16),by omega⟩+2^9*h.val) (rows[(j.val+16)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck17 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+17),by omega⟩+2^9*h.val) (rows[(j.val+17)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck18 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨(j.val+18),by omega⟩+2^9*h.val) (rows[(j.val+18)*4+h.val]?.getD []) := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_pairCheck0 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck0 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+0),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck1 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+1),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck2 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+2),by omega⟩ k b := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_pairCheck1 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck3 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+3),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck4 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+4),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck5 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+5),by omega⟩ k b := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_pairCheck2 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck6 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+6),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck7 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+7),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck8 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+8),by omega⟩ k b := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_pairCheck3 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck9 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+9),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck10 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+10),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck11 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+11),by omega⟩ k b := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_pairCheck4 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck12 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+12),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck13 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+13),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck14 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+14),by omega⟩ k b := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_pairCheck5 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck15 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+15),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck16 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+16),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck17 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+17),by omega⟩ k b := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_pairCheck6 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck18 : ∀j : Fin 1, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨(j.val+18),by omega⟩ k b := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_cliqueCheckFast0 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast0 : ∀j : Fin 6, FastClique 19 both roots cn (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast6 : ∀j : Fin 6, FastClique 19 both roots cn (j.val+6) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast12 : ∀j : Fin 6, FastClique 19 both roots cn (j.val+12) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast18 : ∀j : Fin 6, FastClique 19 both roots cn (j.val+18) := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_cliqueCheckFast1 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast24 : ∀j : Fin 6, FastClique 19 both roots cn (j.val+24) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast30 : ∀j : Fin 5, FastClique 19 both roots cn (j.val+30) := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_treeCheckFast0 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast0 : ∀j : Fin 3, FastMap (g:=9) (required 11 19) (fixed 11 19 A M zero one) trees bins (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast3 : ∀j : Fin 3, FastMap (g:=9) (required 11 19) (fixed 11 19 A M zero one) trees bins (j.val+3) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast6 : ∀j : Fin 3, FastMap (g:=9) (required 11 19) (fixed 11 19 A M zero one) trees bins (j.val+6) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast9 : ∀j : Fin 3, FastMap (g:=9) (required 11 19) (fixed 11 19 A M zero one) trees bins (j.val+9) := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_treeCheckFast1 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast12 : ∀j : Fin 3, FastMap (g:=9) (required 11 19) (fixed 11 19 A M zero one) trees bins (j.val+12) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast15 : ∀j : Fin 3, FastMap (g:=9) (required 11 19) (fixed 11 19 A M zero one) trees bins (j.val+15) := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229_rootCheckFast0 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheckFast0 : ∀j : Fin 12, FastRoot 11 19 roots ix upper trees ⟨(j.val+0),by rw[show roots.size=18 by decide];omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheckFast12 : ∀j : Fin 6, FastRoot 11 19 roots ix upper trees ⟨(j.val+12),by rw[show roots.size=18 by decide];omega⟩ := by decide +kernel
end OddAFast9_229
end

/- Module OddAFast9_229 -/
section
namespace OddAFast9_229
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck : ∀j : Fin 19, ∀h:Fin 4,SmallRow 11 5 9 19 cert M (external 19 OddMask929.M ⟨j.val,by omega⟩+2^9*h.val) (rows[j.val*4+h.val]?.getD []) := by
 intro j
 by_cases h0 : j.val < 1
 · have z := rowCheck0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h1 : j.val < 2
 · have z := rowCheck1 ⟨j.val-1,by omega⟩
   have eq : j.val-1+1=j.val := by omega
   simpa only[eq] using z
 by_cases h2 : j.val < 3
 · have z := rowCheck2 ⟨j.val-2,by omega⟩
   have eq : j.val-2+2=j.val := by omega
   simpa only[eq] using z
 by_cases h3 : j.val < 4
 · have z := rowCheck3 ⟨j.val-3,by omega⟩
   have eq : j.val-3+3=j.val := by omega
   simpa only[eq] using z
 by_cases h4 : j.val < 5
 · have z := rowCheck4 ⟨j.val-4,by omega⟩
   have eq : j.val-4+4=j.val := by omega
   simpa only[eq] using z
 by_cases h5 : j.val < 6
 · have z := rowCheck5 ⟨j.val-5,by omega⟩
   have eq : j.val-5+5=j.val := by omega
   simpa only[eq] using z
 by_cases h6 : j.val < 7
 · have z := rowCheck6 ⟨j.val-6,by omega⟩
   have eq : j.val-6+6=j.val := by omega
   simpa only[eq] using z
 by_cases h7 : j.val < 8
 · have z := rowCheck7 ⟨j.val-7,by omega⟩
   have eq : j.val-7+7=j.val := by omega
   simpa only[eq] using z
 by_cases h8 : j.val < 9
 · have z := rowCheck8 ⟨j.val-8,by omega⟩
   have eq : j.val-8+8=j.val := by omega
   simpa only[eq] using z
 by_cases h9 : j.val < 10
 · have z := rowCheck9 ⟨j.val-9,by omega⟩
   have eq : j.val-9+9=j.val := by omega
   simpa only[eq] using z
 by_cases h10 : j.val < 11
 · have z := rowCheck10 ⟨j.val-10,by omega⟩
   have eq : j.val-10+10=j.val := by omega
   simpa only[eq] using z
 by_cases h11 : j.val < 12
 · have z := rowCheck11 ⟨j.val-11,by omega⟩
   have eq : j.val-11+11=j.val := by omega
   simpa only[eq] using z
 by_cases h12 : j.val < 13
 · have z := rowCheck12 ⟨j.val-12,by omega⟩
   have eq : j.val-12+12=j.val := by omega
   simpa only[eq] using z
 by_cases h13 : j.val < 14
 · have z := rowCheck13 ⟨j.val-13,by omega⟩
   have eq : j.val-13+13=j.val := by omega
   simpa only[eq] using z
 by_cases h14 : j.val < 15
 · have z := rowCheck14 ⟨j.val-14,by omega⟩
   have eq : j.val-14+14=j.val := by omega
   simpa only[eq] using z
 by_cases h15 : j.val < 16
 · have z := rowCheck15 ⟨j.val-15,by omega⟩
   have eq : j.val-15+15=j.val := by omega
   simpa only[eq] using z
 by_cases h16 : j.val < 17
 · have z := rowCheck16 ⟨j.val-16,by omega⟩
   have eq : j.val-16+16=j.val := by omega
   simpa only[eq] using z
 by_cases h17 : j.val < 18
 · have z := rowCheck17 ⟨j.val-17,by omega⟩
   have eq : j.val-17+17=j.val := by omega
   simpa only[eq] using z
 have z := rowCheck18 ⟨j.val-18,by omega⟩
 have eq : j.val-18+18=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck : ∀j : Fin 19, ∀k:Fin 19,∀b:Bool,PairOK 11 5 9 19 cert M zero one bad ⟨j.val,by omega⟩ k b := by
 intro j
 by_cases h0 : j.val < 1
 · have z := pairCheck0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h1 : j.val < 2
 · have z := pairCheck1 ⟨j.val-1,by omega⟩
   have eq : j.val-1+1=j.val := by omega
   simpa only[eq] using z
 by_cases h2 : j.val < 3
 · have z := pairCheck2 ⟨j.val-2,by omega⟩
   have eq : j.val-2+2=j.val := by omega
   simpa only[eq] using z
 by_cases h3 : j.val < 4
 · have z := pairCheck3 ⟨j.val-3,by omega⟩
   have eq : j.val-3+3=j.val := by omega
   simpa only[eq] using z
 by_cases h4 : j.val < 5
 · have z := pairCheck4 ⟨j.val-4,by omega⟩
   have eq : j.val-4+4=j.val := by omega
   simpa only[eq] using z
 by_cases h5 : j.val < 6
 · have z := pairCheck5 ⟨j.val-5,by omega⟩
   have eq : j.val-5+5=j.val := by omega
   simpa only[eq] using z
 by_cases h6 : j.val < 7
 · have z := pairCheck6 ⟨j.val-6,by omega⟩
   have eq : j.val-6+6=j.val := by omega
   simpa only[eq] using z
 by_cases h7 : j.val < 8
 · have z := pairCheck7 ⟨j.val-7,by omega⟩
   have eq : j.val-7+7=j.val := by omega
   simpa only[eq] using z
 by_cases h8 : j.val < 9
 · have z := pairCheck8 ⟨j.val-8,by omega⟩
   have eq : j.val-8+8=j.val := by omega
   simpa only[eq] using z
 by_cases h9 : j.val < 10
 · have z := pairCheck9 ⟨j.val-9,by omega⟩
   have eq : j.val-9+9=j.val := by omega
   simpa only[eq] using z
 by_cases h10 : j.val < 11
 · have z := pairCheck10 ⟨j.val-10,by omega⟩
   have eq : j.val-10+10=j.val := by omega
   simpa only[eq] using z
 by_cases h11 : j.val < 12
 · have z := pairCheck11 ⟨j.val-11,by omega⟩
   have eq : j.val-11+11=j.val := by omega
   simpa only[eq] using z
 by_cases h12 : j.val < 13
 · have z := pairCheck12 ⟨j.val-12,by omega⟩
   have eq : j.val-12+12=j.val := by omega
   simpa only[eq] using z
 by_cases h13 : j.val < 14
 · have z := pairCheck13 ⟨j.val-13,by omega⟩
   have eq : j.val-13+13=j.val := by omega
   simpa only[eq] using z
 by_cases h14 : j.val < 15
 · have z := pairCheck14 ⟨j.val-14,by omega⟩
   have eq : j.val-14+14=j.val := by omega
   simpa only[eq] using z
 by_cases h15 : j.val < 16
 · have z := pairCheck15 ⟨j.val-15,by omega⟩
   have eq : j.val-15+15=j.val := by omega
   simpa only[eq] using z
 by_cases h16 : j.val < 17
 · have z := pairCheck16 ⟨j.val-16,by omega⟩
   have eq : j.val-16+16=j.val := by omega
   simpa only[eq] using z
 by_cases h17 : j.val < 18
 · have z := pairCheck17 ⟨j.val-17,by omega⟩
   have eq : j.val-17+17=j.val := by omega
   simpa only[eq] using z
 have z := pairCheck18 ⟨j.val-18,by omega⟩
 have eq : j.val-18+18=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast : ∀j : Fin 35, FastClique 19 both roots cn j.val := by
 intro j
 by_cases h0 : j.val < 6
 · have z := cliqueCheckFast0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h6 : j.val < 12
 · have z := cliqueCheckFast6 ⟨j.val-6,by omega⟩
   have eq : j.val-6+6=j.val := by omega
   simpa only[eq] using z
 by_cases h12 : j.val < 18
 · have z := cliqueCheckFast12 ⟨j.val-12,by omega⟩
   have eq : j.val-12+12=j.val := by omega
   simpa only[eq] using z
 by_cases h18 : j.val < 24
 · have z := cliqueCheckFast18 ⟨j.val-18,by omega⟩
   have eq : j.val-18+18=j.val := by omega
   simpa only[eq] using z
 by_cases h24 : j.val < 30
 · have z := cliqueCheckFast24 ⟨j.val-24,by omega⟩
   have eq : j.val-24+24=j.val := by omega
   simpa only[eq] using z
 have z := cliqueCheckFast30 ⟨j.val-30,by omega⟩
 have eq : j.val-30+30=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast : ∀j : Fin 18, FastMap (g:=9) (required 11 19) (fixed 11 19 A M zero one) trees bins j.val := by
 intro j
 by_cases h0 : j.val < 3
 · have z := treeCheckFast0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h3 : j.val < 6
 · have z := treeCheckFast3 ⟨j.val-3,by omega⟩
   have eq : j.val-3+3=j.val := by omega
   simpa only[eq] using z
 by_cases h6 : j.val < 9
 · have z := treeCheckFast6 ⟨j.val-6,by omega⟩
   have eq : j.val-6+6=j.val := by omega
   simpa only[eq] using z
 by_cases h9 : j.val < 12
 · have z := treeCheckFast9 ⟨j.val-9,by omega⟩
   have eq : j.val-9+9=j.val := by omega
   simpa only[eq] using z
 by_cases h12 : j.val < 15
 · have z := treeCheckFast12 ⟨j.val-12,by omega⟩
   have eq : j.val-12+12=j.val := by omega
   simpa only[eq] using z
 have z := treeCheckFast15 ⟨j.val-15,by omega⟩
 have eq : j.val-15+15=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheckFast : ∀j : Fin 18, FastRoot 11 19 roots ix upper trees ⟨j.val,by rw[show roots.size=18 by decide];omega⟩ := by
 intro j
 by_cases h0 : j.val < 12
 · have z := rootCheckFast0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 have z := rootCheckFast12 ⟨j.val-12,by omega⟩
 have eq : j.val-12+12=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem prefixCheck : ∀i j:Fin 9,raw 11 A ⟨i.val,by omega⟩ ⟨j.val,by omega⟩=raw 9 OddMask929.A i j:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hom {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](e:Fin 11→V)(be:fits G e (raw 11 A))
 (min:∀k,OddLength G k → 9 ≤ k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5):
 ∃f:V→Fin 5,∀u v,G.Adj u v → (f v=f u+1∨f u=f v+1):=by
 have cp:fits G (cycleFront (show 9≤11 by omega) e) (raw 9 OddMask929.A):=by
  intro i j
  exact (be _ _).trans (by rw[prefixCheck])
 have rowCov:=restrictedRows G cert e be (by omega) cp min cap OddMask929.M M OddMask929.bad rows OddMask929.maskCheck rowCheck
 have co:∀k:Fin cn.size,CliqueCover29.valid 19 both roots cn k.val:=fun k=> fastCliqueSound 19 both roots cn k.val (cliqueCheckFast k)
 have tr:∀k:Fin trees.size,OddMapTree29.Valid (g:=9) (required 11 19) (fixed 11 19 A M zero one) trees k.val:=fun k=>fastMapSound (required 11 19) (fixed 11 19 A M zero one) trees bins k.val (treeCheckFast k)
 have ro:∀k:Fin roots.size,RootOK 11 19 A M one roots ix trees k:=fun k=>fastRootSound 11 19 A M one roots ix upper trees k (by decide +kernel) (rootCheckFast k)
 exact finishFast G cert (by omega) e be min cap M zero one both bad rowCov (by decide +kernel) (by unfold Function.Injective;decide +kernel) pairCheck (by decide +kernel) (by decide +kernel) (by decide +kernel) roots cn co 34 (by decide +kernel) (by decide +kernel) trees ix tr ro
end OddAFast9_229
end

/- Module OddAFast9_329 -/
section
namespace OddAFast9_329
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def A : Array ℕ := #[1282,5,1034,20,40,80,160,320,129,1024,517]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cert : Cert 11 5 A where
 D := ar 11 11 #[#[1,1,-1,-1,1,1,-1,-1,1,0,0],#[1,1,1,-1,-1,1,1,-1,-1,-2,0],#[-1,1,1,1,-1,-1,1,1,-1,0,0],#[-1,-1,1,1,1,-1,-1,1,1,0,0],#[1,-1,-1,1,1,1,-1,-1,1,0,0],#[1,1,-1,-1,1,1,1,-1,-1,0,0],#[-1,1,1,-1,-1,1,1,1,-1,0,0],#[-1,-1,1,1,-1,-1,1,1,1,0,0],#[1,-1,-1,1,1,-1,-1,1,1,0,0],#[0,-2,0,0,0,0,0,0,0,0,2],#[0,0,0,0,0,0,0,0,0,2,0]]
 den := 2
 pd := by decide
 symm := by decide +kernel
 inv := by decide +kernel
 W := ar 11 5 #[#[1,-1,1,-1,0],#[-1,0,0,0,1],#[0,1,-1,1,0],#[0,-1,0,0,0],#[0,0,1,-1,0],#[0,0,-1,0,0],#[0,0,0,1,0],#[0,0,0,-1,0],#[0,0,0,0,0],#[0,0,0,0,1],#[0,0,0,0,-1]]
 d := vals 5 #[2,2,2,2,2]
 positive := by decide +kernel
 gram := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def M : Array ℕ := #[0,512,258,10,532,641]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def zero : Array ℕ := #[62,49,41,21,11,7]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def one : Array ℕ := #[0,0,0,0,0,0]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def both : Array ℕ := #[62,49,41,21,11,7]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def rows : Array (List ℕ) := #[[],[],[],[9,10,11],[],[],[0,1,2,10,11],[0,1,2,10,11],[],[0,1,11,9,10],[],[0,1,11,9,10],[],[],[0,1,2,11,10],[0,1,2,11,10],[],[0,1,2,3,11,9,10],[],[0,1,2,3,11,9,10],[],[],[0,1,2,3,4,11,10],[0,1,2,3,4,11,10],[],[2,3,4,5,11,9,10],[0,8,7,6,5,11,10],[0,8,7,6,5,11,10],[],[0,8,7,6,11,9,10],[2,3,4,5,6,11,10],[0,8,7,6,11,9,10],[],[],[0,1,2,10,11,7,8],[0,1,2,10,11,7,8],[],[0,1,2,10,9,11,8],[],[0,1,2,10,9,11,8],[],[0,1,2,10,9,11,8],[],[0,1,2,10,9,11,8],[],[],[0,1,2,10,11],[0,1,2,10,11],[],[0,1,2,3,11,9,10],[],[0,1,2,3,11,9,10],[],[],[0,1,2,3,4,11,10],[0,1,2,3,4,11,10],[],[0,1,2,3,11,9,10],[0,8,7,6,5,11,10],[0,1,2,3,11,9,10],[],[0,8,7,6,11,9,10],[0,1,2,3,4,11,10],[0,1,2,3,4,11,10],[],[2,3,4,5,11,9,10],[0,1,2,10,11,7,8],[0,1,2,10,11,7,8],[],[0,1,2,10,9,11,8],[2,3,4,5,6,11,10],[0,1,2,10,9,11,8],[],[],[0,1,2,10,11],[0,1,2,10,11]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bad : Array (List ℕ) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0,1,2,12,11,9,10],[],[0,1,2,10,9,11,12],[],[],[],[],[],[],[],[0,1,2,3,12,11,8],[],[4,5,6,7,8,11,12],[],[],[],[],[],[],[],[0,1,2,3,11,12,8],[],[],[],[],[],[3,4,5,6,7,12,11],[],[],[],[0,1,2,11,12,9,10],[],[4,5,6,7,8,12,11],[],[],[],[],[4,5,6,7,12,9,11],[0,1,2,3,4,11,12],[],[],[],[0,1,2,10,9,12,11],[],[],[],[3,4,5,6,7,11,12],[4,5,6,7,11,9,12],[0,1,2,3,4,12,11],[],[]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def roots : Array ℕ := #[19,35,13,37,25]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cn : Array CliqueCover29.Node := #[{mask:=19,root:=some 0,pivot:=0,child:=#[]},{mask:=35,root:=some 1,pivot:=0,child:=#[]},{mask:=51,root:=none,pivot:=4,child:=#[0,0,0,0,0,1]},{mask:=13,root:=some 2,pivot:=0,child:=#[]},{mask:=37,root:=some 3,pivot:=0,child:=#[]},{mask:=45,root:=none,pivot:=3,child:=#[0,0,0,3,0,4]},{mask:=25,root:=some 4,pivot:=0,child:=#[]},{mask:=29,root:=none,pivot:=2,child:=#[0,0,3,0,6,0]},{mask:=63,root:=none,pivot:=1,child:=#[0,2,5,7,0,0]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def upper : Array ℕ := #[66818,24581,33802,16404,32808,80,160,65856,8321,103424,517,0,512,258,10,532,641]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def trees : Array (OddMapTree29.Node 17) := #[{mask:=40959,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,0,1,0,1,0,0,1,0],cycle:=[],delV:=[],delE:=[]},{mask:=73727,upper:=upper,colors:=some #[0,1,0,1,2,3,4,0,1,0,1,0,1,0,0,0,1],cycle:=[],delV:=[],delE:=[]},{mask:=28671,upper:=upper,colors:=some #[0,1,0,1,0,4,3,2,1,0,1,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=77823,upper:=upper,colors:=some #[0,1,0,1,2,3,4,0,1,0,1,0,0,0,0,0,1],cycle:=[],delV:=[],delE:=[]},{mask:=53247,upper:=upper,colors:=some #[0,1,0,1,0,1,2,3,4,0,1,0,0,0,0,1,0],cycle:=[],delV:=[],delE:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ix : Array ℕ := #[0,1,2,3,4]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bins : Array (Array ℕ) := #[#[92693,37930,64,128,256],#[60037,70922,16,32,64],#[129557,1290,128,64,32],#[64133,66826,16,32,64],#[96789,33834,64,128,256]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck0 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+0),by omega⟩+2^9*h.val) (rows[(j.val+0)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck1 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+1),by omega⟩+2^9*h.val) (rows[(j.val+1)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck2 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+2),by omega⟩+2^9*h.val) (rows[(j.val+2)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck3 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+3),by omega⟩+2^9*h.val) (rows[(j.val+3)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck4 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+4),by omega⟩+2^9*h.val) (rows[(j.val+4)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck5 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+5),by omega⟩+2^9*h.val) (rows[(j.val+5)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck6 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+6),by omega⟩+2^9*h.val) (rows[(j.val+6)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck7 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+7),by omega⟩+2^9*h.val) (rows[(j.val+7)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck8 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+8),by omega⟩+2^9*h.val) (rows[(j.val+8)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck9 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+9),by omega⟩+2^9*h.val) (rows[(j.val+9)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck10 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+10),by omega⟩+2^9*h.val) (rows[(j.val+10)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck11 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+11),by omega⟩+2^9*h.val) (rows[(j.val+11)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck12 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+12),by omega⟩+2^9*h.val) (rows[(j.val+12)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck13 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+13),by omega⟩+2^9*h.val) (rows[(j.val+13)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck14 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+14),by omega⟩+2^9*h.val) (rows[(j.val+14)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck15 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+15),by omega⟩+2^9*h.val) (rows[(j.val+15)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck16 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+16),by omega⟩+2^9*h.val) (rows[(j.val+16)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck17 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+17),by omega⟩+2^9*h.val) (rows[(j.val+17)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck18 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨(j.val+18),by omega⟩+2^9*h.val) (rows[(j.val+18)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck : ∀j : Fin 19, ∀h:Fin 4,SmallRow 11 5 9 6 cert M (external 19 OddMask929.M ⟨j.val,by omega⟩+2^9*h.val) (rows[j.val*4+h.val]?.getD []) := by
 intro j
 by_cases h0 : j.val < 1
 · have z := rowCheck0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h1 : j.val < 2
 · have z := rowCheck1 ⟨j.val-1,by omega⟩
   have eq : j.val-1+1=j.val := by omega
   simpa only[eq] using z
 by_cases h2 : j.val < 3
 · have z := rowCheck2 ⟨j.val-2,by omega⟩
   have eq : j.val-2+2=j.val := by omega
   simpa only[eq] using z
 by_cases h3 : j.val < 4
 · have z := rowCheck3 ⟨j.val-3,by omega⟩
   have eq : j.val-3+3=j.val := by omega
   simpa only[eq] using z
 by_cases h4 : j.val < 5
 · have z := rowCheck4 ⟨j.val-4,by omega⟩
   have eq : j.val-4+4=j.val := by omega
   simpa only[eq] using z
 by_cases h5 : j.val < 6
 · have z := rowCheck5 ⟨j.val-5,by omega⟩
   have eq : j.val-5+5=j.val := by omega
   simpa only[eq] using z
 by_cases h6 : j.val < 7
 · have z := rowCheck6 ⟨j.val-6,by omega⟩
   have eq : j.val-6+6=j.val := by omega
   simpa only[eq] using z
 by_cases h7 : j.val < 8
 · have z := rowCheck7 ⟨j.val-7,by omega⟩
   have eq : j.val-7+7=j.val := by omega
   simpa only[eq] using z
 by_cases h8 : j.val < 9
 · have z := rowCheck8 ⟨j.val-8,by omega⟩
   have eq : j.val-8+8=j.val := by omega
   simpa only[eq] using z
 by_cases h9 : j.val < 10
 · have z := rowCheck9 ⟨j.val-9,by omega⟩
   have eq : j.val-9+9=j.val := by omega
   simpa only[eq] using z
 by_cases h10 : j.val < 11
 · have z := rowCheck10 ⟨j.val-10,by omega⟩
   have eq : j.val-10+10=j.val := by omega
   simpa only[eq] using z
 by_cases h11 : j.val < 12
 · have z := rowCheck11 ⟨j.val-11,by omega⟩
   have eq : j.val-11+11=j.val := by omega
   simpa only[eq] using z
 by_cases h12 : j.val < 13
 · have z := rowCheck12 ⟨j.val-12,by omega⟩
   have eq : j.val-12+12=j.val := by omega
   simpa only[eq] using z
 by_cases h13 : j.val < 14
 · have z := rowCheck13 ⟨j.val-13,by omega⟩
   have eq : j.val-13+13=j.val := by omega
   simpa only[eq] using z
 by_cases h14 : j.val < 15
 · have z := rowCheck14 ⟨j.val-14,by omega⟩
   have eq : j.val-14+14=j.val := by omega
   simpa only[eq] using z
 by_cases h15 : j.val < 16
 · have z := rowCheck15 ⟨j.val-15,by omega⟩
   have eq : j.val-15+15=j.val := by omega
   simpa only[eq] using z
 by_cases h16 : j.val < 17
 · have z := rowCheck16 ⟨j.val-16,by omega⟩
   have eq : j.val-16+16=j.val := by omega
   simpa only[eq] using z
 by_cases h17 : j.val < 18
 · have z := rowCheck17 ⟨j.val-17,by omega⟩
   have eq : j.val-17+17=j.val := by omega
   simpa only[eq] using z
 have z := rowCheck18 ⟨j.val-18,by omega⟩
 have eq : j.val-18+18=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck0 : ∀j : Fin 1, ∀k:Fin 6,∀b:Bool,PairOK 11 5 9 6 cert M zero one bad ⟨(j.val+0),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck1 : ∀j : Fin 1, ∀k:Fin 6,∀b:Bool,PairOK 11 5 9 6 cert M zero one bad ⟨(j.val+1),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck2 : ∀j : Fin 1, ∀k:Fin 6,∀b:Bool,PairOK 11 5 9 6 cert M zero one bad ⟨(j.val+2),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck3 : ∀j : Fin 1, ∀k:Fin 6,∀b:Bool,PairOK 11 5 9 6 cert M zero one bad ⟨(j.val+3),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck4 : ∀j : Fin 1, ∀k:Fin 6,∀b:Bool,PairOK 11 5 9 6 cert M zero one bad ⟨(j.val+4),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck5 : ∀j : Fin 1, ∀k:Fin 6,∀b:Bool,PairOK 11 5 9 6 cert M zero one bad ⟨(j.val+5),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck : ∀j : Fin 6, ∀k:Fin 6,∀b:Bool,PairOK 11 5 9 6 cert M zero one bad ⟨j.val,by omega⟩ k b := by
 intro j
 by_cases h0 : j.val < 1
 · have z := pairCheck0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h1 : j.val < 2
 · have z := pairCheck1 ⟨j.val-1,by omega⟩
   have eq : j.val-1+1=j.val := by omega
   simpa only[eq] using z
 by_cases h2 : j.val < 3
 · have z := pairCheck2 ⟨j.val-2,by omega⟩
   have eq : j.val-2+2=j.val := by omega
   simpa only[eq] using z
 by_cases h3 : j.val < 4
 · have z := pairCheck3 ⟨j.val-3,by omega⟩
   have eq : j.val-3+3=j.val := by omega
   simpa only[eq] using z
 by_cases h4 : j.val < 5
 · have z := pairCheck4 ⟨j.val-4,by omega⟩
   have eq : j.val-4+4=j.val := by omega
   simpa only[eq] using z
 have z := pairCheck5 ⟨j.val-5,by omega⟩
 have eq : j.val-5+5=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast0 : ∀j : Fin 6, FastClique 6 both roots cn (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast6 : ∀j : Fin 3, FastClique 6 both roots cn (j.val+6) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast : ∀j : Fin 9, FastClique 6 both roots cn j.val := by
 intro j
 by_cases h0 : j.val < 6
 · have z := cliqueCheckFast0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 have z := cliqueCheckFast6 ⟨j.val-6,by omega⟩
 have eq : j.val-6+6=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast0 : ∀j : Fin 3, FastMap (g:=9) (required 11 6) (fixed 11 6 A M zero one) trees bins (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast3 : ∀j : Fin 2, FastMap (g:=9) (required 11 6) (fixed 11 6 A M zero one) trees bins (j.val+3) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast : ∀j : Fin 5, FastMap (g:=9) (required 11 6) (fixed 11 6 A M zero one) trees bins j.val := by
 intro j
 by_cases h0 : j.val < 3
 · have z := treeCheckFast0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 have z := treeCheckFast3 ⟨j.val-3,by omega⟩
 have eq : j.val-3+3=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheckFast0 : ∀j : Fin 5, FastRoot 11 6 roots ix upper trees ⟨(j.val+0),by rw[show roots.size=5 by decide];omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheckFast : ∀j : Fin 5, FastRoot 11 6 roots ix upper trees ⟨j.val,by rw[show roots.size=5 by decide];omega⟩ := by
 intro j
 exact rootCheckFast0 j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem prefixCheck : ∀i j:Fin 9,raw 11 A ⟨i.val,by omega⟩ ⟨j.val,by omega⟩=raw 9 OddMask929.A i j:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hom {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](e:Fin 11→V)(be:fits G e (raw 11 A))
 (min:∀k,OddLength G k → 9 ≤ k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5):
 ∃f:V→Fin 5,∀u v,G.Adj u v → (f v=f u+1∨f u=f v+1):=by
 have cp:fits G (cycleFront (show 9≤11 by omega) e) (raw 9 OddMask929.A):=by
  intro i j
  exact (be _ _).trans (by rw[prefixCheck])
 have rowCov:=restrictedRows G cert e be (by omega) cp min cap OddMask929.M M OddMask929.bad rows OddMask929.maskCheck rowCheck
 have co:∀k:Fin cn.size,CliqueCover29.valid 6 both roots cn k.val:=fun k=> fastCliqueSound 6 both roots cn k.val (cliqueCheckFast k)
 have tr:∀k:Fin trees.size,OddMapTree29.Valid (g:=9) (required 11 6) (fixed 11 6 A M zero one) trees k.val:=fun k=>fastMapSound (required 11 6) (fixed 11 6 A M zero one) trees bins k.val (treeCheckFast k)
 have ro:∀k:Fin roots.size,RootOK 11 6 A M one roots ix trees k:=fun k=>fastRootSound 11 6 A M one roots ix upper trees k (by decide +kernel) (rootCheckFast k)
 exact finishFast G cert (by omega) e be min cap M zero one both bad rowCov (by decide +kernel) (by unfold Function.Injective;decide +kernel) pairCheck (by decide +kernel) (by decide +kernel) (by decide +kernel) roots cn co 8 (by decide +kernel) (by decide +kernel) trees ix tr ro
end OddAFast9_329
end

/- Module OddAFast9_429 -/
section
namespace OddAFast9_429
open SimpleGraph ErdosSeedContact ErdosOddContacts ErdosShortestOdd ErdosSaturatedGram29 OddAnchorBase29 OddAnchorLabels29 OddAnchorClose29 OddAnchorCloseFast29 OddFast29 ErdosFiniteObstruction
open scoped Matrix
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def A : Array ℕ := #[770,1029,522,1044,40,80,160,320,129,5,10]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cert : Cert 11 5 A where
 D := ar 11 11 #[#[1,1,-1,-1,1,1,-1,-1,1,0,0],#[1,1,-1,-1,-1,1,1,-1,-1,0,2],#[-1,-1,1,1,-1,-1,1,1,-1,2,0],#[-1,-1,1,1,1,-1,-1,1,1,0,0],#[1,-1,-1,1,1,1,-1,-1,1,0,0],#[1,1,-1,-1,1,1,1,-1,-1,0,0],#[-1,1,1,-1,-1,1,1,1,-1,0,0],#[-1,-1,1,1,-1,-1,1,1,1,0,0],#[1,-1,-1,1,1,-1,-1,1,1,0,0],#[0,0,2,0,0,0,0,0,0,0,-2],#[0,2,0,0,0,0,0,0,0,-2,0]]
 den := 2
 pd := by decide
 symm := by decide +kernel
 inv := by decide +kernel
 W := ar 11 5 #[#[1,-1,1,-1,0],#[-1,0,0,0,-1],#[0,1,-1,1,-1],#[0,-1,0,0,0],#[0,0,1,-1,0],#[0,0,-1,0,0],#[0,0,0,1,0],#[0,0,0,-1,0],#[0,0,0,0,0],#[0,0,0,0,1],#[0,0,0,0,1]]
 d := vals 5 #[2,2,2,2,2]
 positive := by decide +kernel
 gram := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def M : Array ℕ := #[0,512,1024,258,20]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def zero : Array ℕ := #[30,9,17,3,5]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def one : Array ℕ := #[0,16,8,4,2]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def both : Array ℕ := #[30,25,25,7,7]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def rows : Array (List ℕ) := #[[],[],[],[0,1,2,3,10,11,9],[],[0,1,2,9,11],[],[0,1,2,3,10,11,9],[],[],[0,1,11,10,3,2,9],[0,1,2,3,10,11,9],[],[0,1,2,11,9],[],[0,1,2,3,10,11,9],[],[],[0,1,10,11,3,2,9],[0,1,2,3,10,11,9],[],[0,1,2,3,4,11,9],[],[0,1,2,3,4,11,9],[],[0,8,7,6,5,11,9],[1,2,3,4,5,11,10],[0,1,2,3,10,11,9],[],[2,3,4,5,6,11,9],[0,1,10,11,6,7,8],[0,1,2,3,10,11,9],[],[0,1,2,9,11,7,8],[3,4,5,6,7,11,10],[0,1,2,3,10,11,9],[],[],[0,1,2,3,10,11,8],[0,1,2,3,10,11,8],[],[],[0,1,2,3,10,11,8],[0,1,2,3,10,11,8],[],[0,1,2,9,11],[],[0,1,2,3,10,11,9],[],[],[0,1,10,11,3,2,9],[0,1,2,3,10,11,9],[],[0,1,2,3,4,11,9],[],[0,1,2,3,4,11,9],[],[0,8,7,6,5,11,9],[0,1,10,11,3,2,9],[0,1,2,3,10,11,9],[],[0,1,2,3,4,11,9],[0,1,10,11,6,7,8],[0,1,2,3,4,11,9],[],[0,1,2,9,11,7,8],[1,2,3,4,5,11,10],[0,1,2,3,10,11,9],[],[2,3,4,5,6,11,9],[0,1,2,3,10,11,8],[0,1,2,3,10,11,8],[],[0,1,2,9,11],[3,4,5,6,7,11,10],[0,1,2,3,10,11,9]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bad : Array (List ℕ) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0,1,2,9,11,12,8],[],[],[],[],[],[],[],[],[],[],[],[0,1,10,11,12,2,9],[],[],[],[0,1,2,9,12,11,8],[],[],[],[],[],[4,5,6,7,8,11,12],[],[],[],[],[],[0,1,10,12,11,2,9],[],[4,5,6,7,8,12,11],[],[]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def roots : Array ℕ := #[11,19,13,21]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def cn : Array CliqueCover29.Node := #[{mask:=11,root:=some 0,pivot:=0,child:=#[]},{mask:=19,root:=some 1,pivot:=0,child:=#[]},{mask:=27,root:=none,pivot:=3,child:=#[0,0,0,0,1]},{mask:=13,root:=some 2,pivot:=0,child:=#[]},{mask:=21,root:=some 3,pivot:=0,child:=#[]},{mask:=29,root:=none,pivot:=3,child:=#[0,0,0,3,4]},{mask:=31,root:=none,pivot:=1,child:=#[0,2,5,0,0]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def trees : Array (OddMapTree29.Node 16) := #[{mask:=24575,upper:=#[770,17413,33290,1044,32808,80,160,320,16513,4101,8202,0,33280,17408,8450,4116],colors:=some #[0,1,0,1,0,4,3,2,1,1,0,0,0,0,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=40959,upper:=#[770,17413,33290,1044,32808,80,160,320,16513,4101,8202,0,33280,17408,8450,4116],colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,0,0,1],cycle:=[],delV:=[],delE:=[]},{mask:=28671,upper:=#[770,17413,33290,1044,32808,80,160,320,16513,4101,8202,0,33280,17408,8450,4116],colors:=some #[0,1,0,1,0,4,3,2,1,1,0,0,0,1,0,0],cycle:=[],delV:=[],delE:=[]},{mask:=45055,upper:=#[770,17413,33290,1044,32808,80,160,320,16513,4101,8202,0,33280,17408,8450,4116],colors:=some #[0,1,0,1,0,1,2,3,4,1,0,0,0,1,0,1],cycle:=[],delV:=[],delE:=[]}]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def ix : Array ℕ := #[0,1,2,3]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def bins : Array (Array ℕ) := #[#[64533,778,128,64,32],#[31765,33322,64,128,256],#[56341,8970,128,64,32],#[23573,41514,64,128,256]]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def upper : Array ℕ := #[770,17413,33290,1044,32808,80,160,320,16513,4101,8202,0,33280,17408,8450,4116]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck0 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+0),by omega⟩+2^9*h.val) (rows[(j.val+0)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck1 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+1),by omega⟩+2^9*h.val) (rows[(j.val+1)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck2 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+2),by omega⟩+2^9*h.val) (rows[(j.val+2)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck3 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+3),by omega⟩+2^9*h.val) (rows[(j.val+3)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck4 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+4),by omega⟩+2^9*h.val) (rows[(j.val+4)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck5 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+5),by omega⟩+2^9*h.val) (rows[(j.val+5)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck6 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+6),by omega⟩+2^9*h.val) (rows[(j.val+6)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck7 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+7),by omega⟩+2^9*h.val) (rows[(j.val+7)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck8 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+8),by omega⟩+2^9*h.val) (rows[(j.val+8)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck9 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+9),by omega⟩+2^9*h.val) (rows[(j.val+9)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck10 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+10),by omega⟩+2^9*h.val) (rows[(j.val+10)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck11 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+11),by omega⟩+2^9*h.val) (rows[(j.val+11)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck12 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+12),by omega⟩+2^9*h.val) (rows[(j.val+12)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck13 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+13),by omega⟩+2^9*h.val) (rows[(j.val+13)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck14 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+14),by omega⟩+2^9*h.val) (rows[(j.val+14)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck15 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+15),by omega⟩+2^9*h.val) (rows[(j.val+15)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck16 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+16),by omega⟩+2^9*h.val) (rows[(j.val+16)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck17 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+17),by omega⟩+2^9*h.val) (rows[(j.val+17)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck18 : ∀j : Fin 1, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨(j.val+18),by omega⟩+2^9*h.val) (rows[(j.val+18)*4+h.val]?.getD []) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rowCheck : ∀j : Fin 19, ∀h:Fin 4,SmallRow 11 5 9 5 cert M (external 19 OddMask929.M ⟨j.val,by omega⟩+2^9*h.val) (rows[j.val*4+h.val]?.getD []) := by
 intro j
 by_cases h0 : j.val < 1
 · have z := rowCheck0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h1 : j.val < 2
 · have z := rowCheck1 ⟨j.val-1,by omega⟩
   have eq : j.val-1+1=j.val := by omega
   simpa only[eq] using z
 by_cases h2 : j.val < 3
 · have z := rowCheck2 ⟨j.val-2,by omega⟩
   have eq : j.val-2+2=j.val := by omega
   simpa only[eq] using z
 by_cases h3 : j.val < 4
 · have z := rowCheck3 ⟨j.val-3,by omega⟩
   have eq : j.val-3+3=j.val := by omega
   simpa only[eq] using z
 by_cases h4 : j.val < 5
 · have z := rowCheck4 ⟨j.val-4,by omega⟩
   have eq : j.val-4+4=j.val := by omega
   simpa only[eq] using z
 by_cases h5 : j.val < 6
 · have z := rowCheck5 ⟨j.val-5,by omega⟩
   have eq : j.val-5+5=j.val := by omega
   simpa only[eq] using z
 by_cases h6 : j.val < 7
 · have z := rowCheck6 ⟨j.val-6,by omega⟩
   have eq : j.val-6+6=j.val := by omega
   simpa only[eq] using z
 by_cases h7 : j.val < 8
 · have z := rowCheck7 ⟨j.val-7,by omega⟩
   have eq : j.val-7+7=j.val := by omega
   simpa only[eq] using z
 by_cases h8 : j.val < 9
 · have z := rowCheck8 ⟨j.val-8,by omega⟩
   have eq : j.val-8+8=j.val := by omega
   simpa only[eq] using z
 by_cases h9 : j.val < 10
 · have z := rowCheck9 ⟨j.val-9,by omega⟩
   have eq : j.val-9+9=j.val := by omega
   simpa only[eq] using z
 by_cases h10 : j.val < 11
 · have z := rowCheck10 ⟨j.val-10,by omega⟩
   have eq : j.val-10+10=j.val := by omega
   simpa only[eq] using z
 by_cases h11 : j.val < 12
 · have z := rowCheck11 ⟨j.val-11,by omega⟩
   have eq : j.val-11+11=j.val := by omega
   simpa only[eq] using z
 by_cases h12 : j.val < 13
 · have z := rowCheck12 ⟨j.val-12,by omega⟩
   have eq : j.val-12+12=j.val := by omega
   simpa only[eq] using z
 by_cases h13 : j.val < 14
 · have z := rowCheck13 ⟨j.val-13,by omega⟩
   have eq : j.val-13+13=j.val := by omega
   simpa only[eq] using z
 by_cases h14 : j.val < 15
 · have z := rowCheck14 ⟨j.val-14,by omega⟩
   have eq : j.val-14+14=j.val := by omega
   simpa only[eq] using z
 by_cases h15 : j.val < 16
 · have z := rowCheck15 ⟨j.val-15,by omega⟩
   have eq : j.val-15+15=j.val := by omega
   simpa only[eq] using z
 by_cases h16 : j.val < 17
 · have z := rowCheck16 ⟨j.val-16,by omega⟩
   have eq : j.val-16+16=j.val := by omega
   simpa only[eq] using z
 by_cases h17 : j.val < 18
 · have z := rowCheck17 ⟨j.val-17,by omega⟩
   have eq : j.val-17+17=j.val := by omega
   simpa only[eq] using z
 have z := rowCheck18 ⟨j.val-18,by omega⟩
 have eq : j.val-18+18=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck0 : ∀j : Fin 1, ∀k:Fin 5,∀b:Bool,PairOK 11 5 9 5 cert M zero one bad ⟨(j.val+0),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck1 : ∀j : Fin 1, ∀k:Fin 5,∀b:Bool,PairOK 11 5 9 5 cert M zero one bad ⟨(j.val+1),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck2 : ∀j : Fin 1, ∀k:Fin 5,∀b:Bool,PairOK 11 5 9 5 cert M zero one bad ⟨(j.val+2),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck3 : ∀j : Fin 1, ∀k:Fin 5,∀b:Bool,PairOK 11 5 9 5 cert M zero one bad ⟨(j.val+3),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck4 : ∀j : Fin 1, ∀k:Fin 5,∀b:Bool,PairOK 11 5 9 5 cert M zero one bad ⟨(j.val+4),by omega⟩ k b := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem pairCheck : ∀j : Fin 5, ∀k:Fin 5,∀b:Bool,PairOK 11 5 9 5 cert M zero one bad ⟨j.val,by omega⟩ k b := by
 intro j
 by_cases h0 : j.val < 1
 · have z := pairCheck0 ⟨j.val-0,by omega⟩
   have eq : j.val-0+0=j.val := by omega
   simpa only[eq] using z
 by_cases h1 : j.val < 2
 · have z := pairCheck1 ⟨j.val-1,by omega⟩
   have eq : j.val-1+1=j.val := by omega
   simpa only[eq] using z
 by_cases h2 : j.val < 3
 · have z := pairCheck2 ⟨j.val-2,by omega⟩
   have eq : j.val-2+2=j.val := by omega
   simpa only[eq] using z
 by_cases h3 : j.val < 4
 · have z := pairCheck3 ⟨j.val-3,by omega⟩
   have eq : j.val-3+3=j.val := by omega
   simpa only[eq] using z
 have z := pairCheck4 ⟨j.val-4,by omega⟩
 have eq : j.val-4+4=j.val := by omega
 simpa only[eq] using z
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast0 : ∀j : Fin 7, FastClique 5 both roots cn (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cliqueCheckFast : ∀j : Fin 7, FastClique 5 both roots cn j.val := by
 intro j
 exact cliqueCheckFast0 j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast0 : ∀j : Fin 4, FastMap (g:=9) (required 11 5) (fixed 11 5 A M zero one) trees bins (j.val+0) := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem treeCheckFast : ∀j : Fin 4, FastMap (g:=9) (required 11 5) (fixed 11 5 A M zero one) trees bins j.val := by
 intro j
 exact treeCheckFast0 j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheckFast0 : ∀j : Fin 4, FastRoot 11 5 roots ix upper trees ⟨(j.val+0),by rw[show roots.size=4 by decide];omega⟩ := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootCheckFast : ∀j : Fin 4, FastRoot 11 5 roots ix upper trees ⟨j.val,by rw[show roots.size=4 by decide];omega⟩ := by
 intro j
 exact rootCheckFast0 j
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem prefixCheck : ∀i j:Fin 9,raw 11 A ⟨i.val,by omega⟩ ⟨j.val,by omega⟩=raw 9 OddMask929.A i j:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem hom {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](e:Fin 11→V)(be:fits G e (raw 11 A))
 (min:∀k,OddLength G k → 9 ≤ k)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5):
 ∃f:V→Fin 5,∀u v,G.Adj u v → (f v=f u+1∨f u=f v+1):=by
 have cp:fits G (cycleFront (show 9≤11 by omega) e) (raw 9 OddMask929.A):=by
  intro i j
  exact (be _ _).trans (by rw[prefixCheck])
 have rowCov:=restrictedRows G cert e be (by omega) cp min cap OddMask929.M M OddMask929.bad rows OddMask929.maskCheck rowCheck
 have co:∀k:Fin cn.size,CliqueCover29.valid 5 both roots cn k.val:=fun k=> fastCliqueSound 5 both roots cn k.val (cliqueCheckFast k)
 have tr:∀k:Fin trees.size,OddMapTree29.Valid (g:=9) (required 11 5) (fixed 11 5 A M zero one) trees k.val:=fun k=>fastMapSound (required 11 5) (fixed 11 5 A M zero one) trees bins k.val (treeCheckFast k)
 have ro:∀k:Fin roots.size,RootOK 11 5 A M one roots ix trees k:=fun k=>fastRootSound 11 5 A M one roots ix upper trees k (by decide +kernel) (rootCheckFast k)
 exact finishFast G cert (by omega) e be min cap M zero one both bad rowCov (by decide +kernel) (by unfold Function.Injective;decide +kernel) pairCheck (by decide +kernel) (by decide +kernel) (by decide +kernel) roots cn co 6 (by decide +kernel) (by decide +kernel) trees ix tr ro
end OddAFast9_429
end

/- Module OddFiveResidual29 -/
section
namespace OddFiveResidual29
open SimpleGraph ErdosSeedContact ErdosShortestOdd OddCycleRoute29
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem c9(e:Fin 9→V)(be:fits G e (raw 9 OddA9_029.A))(minimal:∀k,OddLength G k → 9 ≤ k)
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5):IsC5 G:=by
 apply OddCycleSolve929.solve G e be minimal
 · intro i h
   obtain ⟨r,rr⟩:=h
   fin_cases i
   · exact OddAFast9_129.hom G r rr minimal cap
 · intro i h
   obtain ⟨r,rr⟩:=h
   fin_cases i
   · exact OddAFast9_229.hom G r rr minimal cap
   · exact OddAFast9_329.hom G r rr minimal cap
   · exact OddAFast9_429.hom G r rr minimal cap
 · intro i;exact i.elim0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem residual(tri:G.CliqueFree 3)(no5:No5 G)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤5)
 (a1:¬(∃ a : Array ℕ, a ∈ [#[66,5,10,20,40,80,33,256,128],#[322,5,10,20,40,80,33,256,129],#[322,5,266,20,40,80,33,256,133],#[194,5,10,276,40,80,33,257,136],#[194,261,10,276,40,80,33,257,138],#[194,261,10,20,40,80,289,1,66],#[194,261,138,276,40,80,33,5,10]] ∧ ∃ e:Fin 9→V,∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true))
 (a2:¬(∃ a : Array ℕ, a ∈ [#[450,517,10,20,40,80,33,513,1,130],#[450,517,10,20,40,80,33,1,513,258],#[194,261,522,20,40,80,33,1,2,4]] ∧ ∃ e:Fin 10→V,∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true))
 (a3:¬(∃ a : Array ℕ, a ∈ [#[194,261,522,20,40,80,33,257,642,260],#[194,261,10,532,40,80,33,257,130,8],#[194,261,10,20,552,80,33,1,2,16]] ∧ ∃ e:Fin 10→V,∀i j,G.Adj (e i) (e j) ↔ ((getElem? a i.val).getD 0).testBit j.val=true)):IsC5 G:=by
 apply route G tri no5 cap
 · intro e be min
   apply OddCycleSolve729.solve G e be min
   · intro i;exact i.elim0
   · intro i h
     obtain ⟨r,rr⟩:=h
     fin_cases i
     · exact False.elim (a1 ⟨#[66,5,10,20,40,80,33,256,128],by decide +kernel,r,rr⟩)
     · exact False.elim (a1 ⟨#[322,5,10,20,40,80,33,256,129],by decide +kernel,r,rr⟩)
     · exact False.elim (a1 ⟨#[322,5,266,20,40,80,33,256,133],by decide +kernel,r,rr⟩)
     · exact False.elim (a1 ⟨#[194,5,10,276,40,80,33,257,136],by decide +kernel,r,rr⟩)
     · exact False.elim (a1 ⟨#[194,261,10,276,40,80,33,257,138],by decide +kernel,r,rr⟩)
     · exact False.elim (a1 ⟨#[194,261,10,20,40,80,289,1,66],by decide +kernel,r,rr⟩)
     · exact False.elim (a1 ⟨#[194,261,138,276,40,80,33,5,10],by decide +kernel,r,rr⟩)
   · intro i h
     obtain ⟨r,rr⟩:=h
     fin_cases i
     · exact False.elim (a2 ⟨#[450,517,10,20,40,80,33,513,1,130],by decide +kernel,r,rr⟩)
     · exact False.elim (a2 ⟨#[450,517,10,20,40,80,33,1,513,258],by decide +kernel,r,rr⟩)
     · exact False.elim (a2 ⟨#[194,261,522,20,40,80,33,1,2,4],by decide +kernel,r,rr⟩)
     · exact False.elim (a3 ⟨#[194,261,522,20,40,80,33,257,642,260],by decide +kernel,r,rr⟩)
     · exact False.elim (a3 ⟨#[194,261,10,532,40,80,33,257,130,8],by decide +kernel,r,rr⟩)
     · exact False.elim (a3 ⟨#[194,261,10,20,552,80,33,1,2,16],by decide +kernel,r,rr⟩)
 · intro e be min;exact c9 G e be min cap
end OddFiveResidual29
end

set_option maxHeartbeats 50000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R10_H1_R1.H1 := by
 intro V _ _ G _ tri no5 cap a1 a2 a3
 exact OddFiveResidual29.residual G tri no5 cap a1 a2 a3
