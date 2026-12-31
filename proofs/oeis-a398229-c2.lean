import OMAStatements.S_oeis_a398229_c2
namespace Oeisa398229Proof
open Polynomial OMA.S_oeis_a398229_c2
open scoped BigOperators
open Classical
noncomputable def letters1 : Finset (ZMod 2)[X] :=
  {X, X + 1}
noncomputable def letters2 : Finset (ZMod 2)[X] :=
  {X ^ 2, X ^ 2 + 1, X ^ 2 + X, X ^ 2 + X + 1}
noncomputable def consFinset (Lset : Finset (ZMod 2)[X]) (Sset : Finset (List (ZMod 2)[X])) :
    Finset (List (ZMod 2)[X]) :=
  (Lset ×ˢ Sset).image fun p => p.1 :: p.2
noncomputable def W : ℕ → Finset (List (ZMod 2)[X])
  | 0 => {[]}
  | 1 => consFinset letters1 {[]}
  | n + 2 => consFinset letters1 (W (n + 1)) ∪ consFinset letters2 (W n)
def F (n : ℕ) : ℕ := 2 ^ n * Nat.fib (n + 1)
def chi (c : ZMod 2) : ℝ := if c = 0 then 1 else -1
noncomputable def pair (n : ℕ) (θ : Fin n → ZMod 2) (p : (ZMod 2)[X]) : ZMod 2 :=
  ∑ i : Fin n, θ i * p.coeff i.val
noncomputable def S (n : ℕ) (θ : Fin n → ZMod 2) : ℝ :=
  ∑ w ∈ W n, chi (pair n θ (cont w))
noncomputable def r (n : ℕ) (θ : Fin n → ZMod 2) : ℝ :=
  |S n θ| / (F n : ℝ)
noncomputable def polyOfTheta (n : ℕ) (θ : Fin n → ZMod 2) : (ZMod 2)[X] :=
  ∑ i : Fin n, C (θ i) * X ^ (n - 1 - i.val)
noncomputable def thetaOfPoly (n : ℕ) (f : (ZMod 2)[X]) : Fin n → ZMod 2 :=
  fun i => f.coeff (n - 1 - i.val)
noncomputable def polysLt (k : ℕ) : Finset (ZMod 2)[X] :=
  (Finset.univ : Finset (Fin k → ZMod 2)).image (polyOfTheta k)
noncomputable def monicLt (M : ℕ) : Finset (ZMod 2)[X] :=
  (polysLt M).filter Monic
noncomputable def coprimeLt (m : (ZMod 2)[X]) : Finset (ZMod 2)[X] :=
  (polysLt m.natDegree).filter fun a => IsCoprime a m
noncomputable def BoxTuple (M : ℕ) : Finset ((ZMod 2)[X] × (ZMod 2)[X] × (ZMod 2)[X]) :=
  (monicLt M).biUnion fun m =>
    (coprimeLt m).biUnion fun a =>
      (polysLt M).image fun b => (m, a, b)
noncomputable def boxPoly (n : ℕ) (t : (ZMod 2)[X] × (ZMod 2)[X] × (ZMod 2)[X]) : (ZMod 2)[X] :=
  (t.2.1 * X ^ n) /ₘ t.1 + t.2.2
noncomputable def boxTheta (n : ℕ) (t : (ZMod 2)[X] × (ZMod 2)[X] × (ZMod 2)[X]) :
    Fin n → ZMod 2 :=
  thetaOfPoly n (boxPoly n t)
noncomputable def BoxFinset (n M : ℕ) : Finset (Fin n → ZMod 2) :=
  (BoxTuple M).image (boxTheta n)
noncomputable def B (n M : ℕ) : ℝ :=
  ∑ θ ∈ BoxFinset n M, (r n θ) ^ 2
noncomputable def resMod (m x : (ZMod 2)[X]) : ZMod 2 :=
  if m.natDegree = 0 then 0 else (x %ₘ m).coeff (m.natDegree - 1)
noncomputable def PrimSet (m : (ZMod 2)[X]) : Finset ((ZMod 2)[X] × (ZMod 2)[X]) :=
  (polysLt m.natDegree ×ˢ polysLt m.natDegree).filter fun pq =>
    ∀ d : (ZMod 2)[X], d ∣ pq.1 → d ∣ pq.2 → d ∣ m → IsUnit d
noncomputable def primStep (m q : (ZMod 2)[X]) (pq : (ZMod 2)[X] × (ZMod 2)[X]) :
    (ZMod 2)[X] × (ZMod 2)[X] :=
  ((q * pq.1 + pq.2) %ₘ m, pq.1 %ₘ m)
noncomputable def primWalk (m : (ZMod 2)[X]) :
    List (ZMod 2)[X] → (ZMod 2)[X] × (ZMod 2)[X] → (ZMod 2)[X] × (ZMod 2)[X]
  | [], pq => pq
  | q :: l, pq => primStep m q (primWalk m l pq)
noncomputable def ramanujanAvg (m a : (ZMod 2)[X]) : ℝ :=
  ((PrimSet m).card : ℝ)⁻¹ * ∑ pq ∈ PrimSet m, chi (resMod m (a * pq.1))
noncomputable def L (M : ℕ) : ℝ :=
  ∑ m ∈ monicLt M, ∑ a ∈ coprimeLt m, (ramanujanAvg m a) ^ 2
def smallMod (d m : ℕ) (p : (ZMod 2)[X]) : Prop :=
  ∀ k : ℕ, d - m ≤ k → k < d → p.coeff k = 0
noncomputable def pdet (C C' : (ZMod 2)[X] × (ZMod 2)[X]) : (ZMod 2)[X] :=
  C.1 * C'.2 + C.2 * C'.1
def InMajorArc (d Lval κ : ℕ) (θ : Fin d → ZMod 2) : Prop :=
  ∃ m a : (ZMod 2)[X],
    m.Monic ∧ m.natDegree = Lval ∧ a %ₘ m = a ∧ IsCoprime a m ∧
    let u := polyOfTheta d θ * m + a * X ^ d
    if 3 ≤ κ then u ≠ 0 ∧ u.natDegree = Lval + κ
    else u = 0 ∨ u.natDegree ≤ Lval + 2
def matVec {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (P : Ω → Ω → ℝ) : Ω → ℝ :=
  fun y => ∑ x : Ω, μ x * P x y
def l1Dist {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) : ℝ :=
  ∑ x : Ω, |μ x - ν x|
def matPow {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : Ω → Ω → ℝ) : ℕ → Ω → Ω → ℝ
  | 0 => fun x y => if x = y then 1 else 0
  | n + 1 => fun x z => ∑ y : Ω, matPow P n x y * P y z
def PropPcoin : Prop :=
  ∀ (d Lstar : ℕ) (Z : Finset (Fin d → ZMod 2)),
    4 ≤ Lstar →
    let s := max ((d + Lstar + 2) / 2) (d + 1 - Lstar / 2)
    s ≤ d - 1 →
    (∀ θ ∈ Z, ∀ Δ : (ZMod 2)[X], Δ ≠ 0 → Δ.natDegree < Lstar →
      ¬ smallMod d Lstar (polyOfTheta d θ * Δ)) →
    (∑ θ ∈ Z, r d θ) ≤
      (2 : ℝ) ^ (s + 1) * Real.sqrt 2 / Real.sqrt (F d : ℝ) * Real.sqrt (Z.card : ℝ)
def PropPM : Prop :=
  ∀ (d Lval κ : ℕ) (Z : Finset (Fin d → ZMod 2)),
    2 ≤ κ →
    let s := 2 * Lval + κ + 2
    let t := Lval / 2
    let j := if 3 ≤ κ then (κ - 1) / 2 else 0
    s + j + t + 2 ≤ d →
    (∀ θ ∈ Z, InMajorArc d Lval κ θ) →
    (∑ θ ∈ Z, r d θ) ≤
      (3 * (2 : ℝ) ^ (s + 1) / Real.sqrt ((F (s - 1) : ℝ) * (F (j + t) : ℝ))) *
        Real.sqrt (Z.card : ℝ)
def HalfATailProp : Prop :=
  ∀ ε > 0, ∀ M₀ : ℕ, ∃ M ≥ max M₀ 1, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    (∑ θ : Fin n → ZMod 2, (r n θ) ^ 2) - B n M < ε
def Sec3Props : Prop :=
  Filter.Tendsto L Filter.atTop (nhds C₀) ∧
  (∀ m : (ZMod 2)[X], m.Monic → ∀ u ∈ PrimSet m, ∀ v ∈ PrimSet m,
    ∃ w : List (ZMod 2)[X],
      (∀ q ∈ w, q.natDegree = 1 ∨ q.natDegree = 2) ∧ primWalk m w u = v) ∧
  (∀ m : (ZMod 2)[X], m.Monic → ∀ (d : ℕ) (φ : (ZMod 2)[X] × (ZMod 2)[X] → ZMod d),
    0 < d →
    (∀ u ∈ PrimSet m, ∀ q : (ZMod 2)[X], (q.natDegree = 1 ∨ q.natDegree = 2) →
      φ (primStep m q u) = φ u + (q.natDegree : ZMod d)) →
    d = 1) ∧
  (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (P : Ω → Ω → ℝ) (π ν μ : Ω → ℝ) (K : ℕ) (δ : ℝ),
    0 < K → 0 < δ → δ ≤ 1 →
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) →
    (∀ y, 0 ≤ ν y) → (∑ y, ν y = 1) →
    matVec π P = π →
    (∀ x y, δ * ν y ≤ matPow P K x y) →
    (∑ x, μ x = ∑ x, π x) →
    Filter.Tendsto (fun n : ℕ => l1Dist (matVec μ (matPow P n)) π) Filter.atTop (nhds 0))
namespace Sec1
open Polynomial Finset Real Filter
abbrev Y:=ℝ
abbrev Q:=ℚ
abbrev sls:=@Finset.sum_le_sum
abbrev scg:=@Finset.sum_congr
abbrev mI:=@Finset.mem_image
abbrev mP:=@Finset.mem_product
abbrev mC:=@Finset.mem_Ico
abbrev ndm:=@Polynomial.natDegree_mul
abbrev pwM:=@pow_mul
abbrev nal:=@Polynomial.natDegree_add_le
abbrev pll:=@pow_le_pow_left₀
abbrev mxp:=@Polynomial.monic_X_pow
abbrev nxp:=@Polynomial.natDegree_X_pow
abbrev mbd:=@Polynomial.modByMonic_add_div
abbrev mlm:=@mul_le_mul_of_nonneg_left
abbrev mpp:=@mul_pow
abbrev snn:=@Finset.sum_nonneg
abbrev lcz:=@Polynomial.leadingCoeff_ne_zero
abbrev clc:=@Finset.card_le_card
abbrev fss:=@Finset.filter_subset
abbrev P2:=(ZMod 2)[X]
abbrev Qn (n:ℕ):=Fin n->ZMod 2
abbrev mF:=@Finset.mem_filter
abbrev dgn:=@Polynomial.degree_eq_natDegree
abbrev czl:=@Polynomial.coeff_eq_zero_of_natDegree_lt
noncomputable abbrev pf:=@polyOfTheta
noncomputable abbrev tP:=@thetaOfPoly
lemma z2c (c:ZMod 2):c=0\/c=1:=by revert c;decide
lemma z2s (x:ZMod 2):x+x=0:=by rcases z2c x with rfl|rfl <;> decide
lemma z2e {x y:ZMod 2} (h:x+y=0):x=y:=by rcases z2c x with rfl|rfl <;> rcases z2c y with rfl|rfl <;> simp_all
lemma pas (p:P2):p+p=0:=CharTwo.add_self_eq_zero p
lemma peq {p q:P2} (h:p+q=0):p=q:=CharTwo.add_eq_zero.mp h
lemma pmn {p:P2} (hp:p≠0):p.Monic:=by
 have h:=lcz.mpr hp;rcases z2c p.leadingCoeff with h0|h1
 . exact absurd h0 h
 . exact h1
lemma mbs {x m:P2} (hm:m.Monic):x%ₘ m=x↔x=0\/x.natDegree< m.natDegree:=by
 constructor
 . intro h;by_cases hx:x=0
   . exact Or.inl hx
   . right;have h1:m≠1:=by rintro rfl;exact hx (by simpa[modByMonic_one] using h.symm)
     rw[<- h];exact natDegree_modByMonic_lt x hm h1
 . rintro (rfl|h)
   . simp
   . exact (modByMonic_eq_self_iff hm).mpr (by
      by_cases hx:x=0
      . rw[hx,degree_zero,dgn hm.ne_zero];exact WithBot.bot_lt_coe _
      . rw[dgn hx,dgn hm.ne_zero];exact_mod_cast h)
lemma ml1 (q:P2):q∈ letters1↔q.natDegree=1:=by
 constructor
 . intro h;simp only[letters1,mem_insert,mem_singleton] at h;rcases h with rfl|rfl <;> compute_degree!
 . intro h
   have h1:q.coeff 1=1:=by simpa[h] using (pmn (by rintro rfl;simp at h:q≠0)).coeff_natDegree
   have he:q=X+C (q.coeff 0):=by
    ext k;match k with
   |0=>simp
   |1=>simp[h1]
   |k+2=>simp[czl (by omega:q.natDegree< k+2),coeff_X_of_ne_one (by omega:k+2≠1)]
   rcases z2c (q.coeff 0) with h0|h0 <;> rw[he,h0] <;> simp[letters1]
lemma ml2 (q:P2):q∈ letters2↔q.natDegree=2:=by
 constructor
 . intro h;simp only[letters2,mem_insert,mem_singleton] at h;rcases h with rfl|rfl|rfl|rfl <;> compute_degree!
 . intro h
   have h2:q.coeff 2=1:=by simpa[h] using (pmn (by rintro rfl;simp at h:q≠0)).coeff_natDegree
   have he:q=X^2+C (q.coeff 1)*X+C (q.coeff 0):=by
    ext k;match k with
   |0=>simp[coeff_X_pow]
   |1=>simp[coeff_X_pow]
   |2=>simp[coeff_X_pow,h2]
   |k+3=>simp[czl (by omega:q.natDegree< k+3),coeff_X_pow]
   rcases z2c (q.coeff 1) with h1|h1 <;> rcases z2c (q.coeff 0) with h0|h0 <;> rw[he,h1,h0] <;> simp[letters2]
lemma neC {p q:P2} (k:ℕ) (h:p.coeff k≠q.coeff k):p≠q:=fun e=>h (congrArg (fun x:P2=>x.coeff k) e)
lemma cl1:letters1.card=2:=by simp[letters1,neC 0 (by simp:(X:P2).coeff 0≠(X+1:P2).coeff 0)]
lemma cl2:letters2.card=4:=by
 simp[letters2,neC 0 (by simp[coeff_X_pow]:(X^2:P2).coeff 0≠(X^2+1:P2).coeff 0),
  neC 1 (by simp[coeff_X_pow]:(X^2:P2).coeff 1≠(X^2+X:P2).coeff 1),
  neC 0 (by simp[coeff_X_pow]:(X^2:P2).coeff 0≠(X^2+X+1:P2).coeff 0),
  neC 0 (by simp[coeff_X_pow]:(X^2+1:P2).coeff 0≠(X^2+X:P2).coeff 0),
  neC 1 (by simp[coeff_X_pow]:(X^2+1:P2).coeff 1≠(X^2+X+1:P2).coeff 1),
  neC 0 (by simp[coeff_X_pow]:(X^2+X:P2).coeff 0≠(X^2+X+1:P2).coeff 0)]
lemma mcf {A:Finset P2} {S:Finset (List P2)} {l:List P2}:l∈ consFinset A S↔∃ q∈ A,∃ t∈ S,l=q::t:=by simp only[consFinset,mI,mP,Prod.exists];exact ⟨fun ⟨q,t,⟨hq,ht⟩,he⟩=>⟨q,hq,t,ht,he.symm⟩,fun ⟨q,hq,t,ht,he⟩=>⟨q,t,⟨hq,ht⟩,he.symm⟩⟩
lemma ccf (A:Finset P2) (S:Finset (List P2)):(consFinset A S).card=A.card*S.card:=by
 unfold consFinset;rw[Finset.card_image_of_injOn]
 . simp[card_product]
 . intro x _ y _ h;simp only[List.cons.injEq] at h;exact Prod.ext h.1 h.2
lemma mW (n:ℕ) (l:List P2):l∈ W n↔IsSeq n l:=by
 induction n using Nat.strong_induction_on generalizing l with
|h n ih=>
  match n with
 |0=>
   simp only[W,mem_singleton,IsSeq];refine ⟨fun h=>by subst h;simp,fun ⟨hd,hs⟩=>?_⟩
   cases l with
  |nil=>rfl
  |cons q t=>simp only[List.map_cons,List.sum_cons] at hs;have:=hd q (by simp);omega
 |1=>
   simp only[W,mcf,ml1,mem_singleton,IsSeq];refine ⟨fun ⟨q,hq,t,ht,he⟩=>by subst ht;subst he;simp[hq],fun ⟨hd,hs⟩=>?_⟩
   cases l with
  |nil=>simp at hs
  |cons q t=>
    simp only[List.map_cons,List.sum_cons] at hs;rcases hd q (by simp) with h1|h2
    . have ht0:(t.map fun r=>r.natDegree).sum=0:=by simpa[h1] using hs
      have hte:t=[]:=by
       cases t with
      |nil=>rfl
      |cons r u=>simp only[List.map_cons,List.sum_cons] at ht0;have:=hd r (by simp);omega
      exact ⟨q,h1,[],rfl,by simp[hte]⟩
    . omega
 |n+2=>
   simp only[W,mem_union,mcf,ml1,ml2,IsSeq]
   constructor
   . rintro (⟨q,hq,t,ht,rfl⟩|⟨q,hq,t,ht,rfl⟩)
     . obtain ⟨hd,hs⟩:=(ih (n+1) (by omega) t).mp ht
       exact ⟨fun r hr=>by rcases List.mem_cons.mp hr with rfl|hr;exact Or.inl hq;exact hd r hr,by simp[hq,hs];omega⟩
     . obtain ⟨hd,hs⟩:=(ih n (by omega) t).mp ht
       exact ⟨fun r hr=>by rcases List.mem_cons.mp hr with rfl|hr;exact Or.inr hq;exact hd r hr,by simp[hq,hs];omega⟩
   . rintro ⟨hd,hs⟩
     cases l with
    |nil=>simp at hs
    |cons q t=>
      simp only[List.map_cons,List.sum_cons] at hs;have dt:∀ r∈ t,r.natDegree=1\/r.natDegree=2:=fun r hr=>hd r (List.mem_cons_of_mem q hr)
      rcases hd q (by simp) with h1|h2
      . exact Or.inl ⟨q,h1,t,(ih (n+1) (by omega) t).mpr ⟨dt,by omega⟩,rfl⟩
      . exact Or.inr ⟨q,h2,t,(ih n (by omega) t).mpr ⟨dt,by omega⟩,rfl⟩
lemma cW (n:ℕ):(W n).card=F n:=by
 unfold F;induction n using Nat.strong_induction_on with
|h n ih=>
  match n with
 |0=>simp[W]
 |1=>simp[W,ccf,cl1]
 |n+2=>
   rw[W,card_union_of_disjoint]
   . rw[ccf,ccf,cl1,cl2,ih (n+1) (by omega),ih n (by omega),show n+2+1=n+3 by omega,show n+1+1=n+2 by omega,show Nat.fib (n+3)=Nat.fib (n+1)+Nat.fib (n+2) from Nat.fib_add_two];ring
   . rw[disjoint_left];intro l h1 h2;rw[mcf] at h1 h2
     rcases h1 with ⟨q1,hq1,_,_,rfl⟩;rcases h2 with ⟨q2,hq2,_,_,he⟩;simp only[List.cons.injEq] at he;rw[ml1] at hq1;rw[ml2] at hq2;rw[he.1] at hq1;omega
lemma Fp (n:ℕ):0< F n:=Nat.mul_pos (by positivity) (Nat.fib_pos.mpr (Nat.succ_pos n))
lemma F4 (n:ℕ):F n<=4^n:=by
 unfold F;have h:Nat.fib (n+1)<=2^n:=by
  induction n using Nat.strong_induction_on with
 |h n ih=>
   match n with
  |0=>simp
  |1=>simp
  |n+2=>
    rw[Nat.fib_add_two];have h1:=ih (n+1) (by omega);have h0:=ih n (by omega);have hp:2^n<=2^(n+1):=Nat.pow_le_pow_right (by norm_num) (by omega);have h2:2^(n+2)=2^(n+1)+2^(n+1):=by ring
    omega
 calc 2^n*Nat.fib (n+1)<=2^n*2^n:=Nat.mul_le_mul_left _ h
  _=4^n:=by rw[<- mpp];norm_num
lemma flr (n:ℕ):(5/8:Q)*(8/5:Q)^n<=(Nat.fib (n+1):Q):=by
 induction n using Nat.strong_induction_on with
|h n ih=>
  match n with
 |0=>norm_num
 |1=>norm_num
 |n+2=>
   have h0:=ih n (by omega);have h1:=ih (n+1) (by omega);have hr:(Nat.fib (n+3):Q)=(Nat.fib (n+2):Q)+(Nat.fib (n+1):Q):=by exact_mod_cast (by rw[Nat.fib_add_two,add_comm]:Nat.fib (n+3)=Nat.fib (n+2)+Nat.fib (n+1))
   rw[show n+2+1=n+3 by omega,hr]
   calc _=((5/8:Q)*(8/5)^n)*(8/5)^2:=by ring
    _<=((5/8:Q)*(8/5)^n)*((8/5)+1):=by gcongr;norm_num
    _=(5/8:Q)*(8/5)^(n+1)+(5/8:Q)*(8/5)^n:=by ring
    _<=_:=add_le_add h1 h0
lemma Frl (n:ℕ):(5/8:Y)*(16/5:Y)^n<=(F n:Y):=by
 have hq:(5/8:Q)*(16/5:Q)^n<=(F n:Q):=by
  unfold F;push_cast
  calc _=(2:Q)^n*((5/8:Q)*(8/5)^n):=by rw[show (16/5:Q)=2*(8/5) by norm_num,mpp];ring
   _<=(2:Q)^n*(Nat.fib (n+1):Q):=by gcongr;exact flr n
 simpa using (show (((5/8:Q)*(16/5:Q)^n:Q):Y)<=((F n:Q):Y) by exact_mod_cast hq)
lemma ap (n:ℕ) {l:List P2} (hl:IsSeq n l):
 (aux l).1.Monic/\(aux l).1.natDegree=n/\(l=[]/\(aux l).2=0\/(aux l).2.Monic/\(aux l).2.natDegree< n):=by
 induction l generalizing n with
|nil=>obtain ⟨_,hs⟩:=hl;simp at hs;subst hs;exact ⟨monic_one,by change (1:P2).natDegree=0;simp,Or.inl ⟨rfl,rfl⟩⟩
|cons q t ih=>
  obtain ⟨hd,hs⟩:=hl;simp only[List.map_cons,List.sum_cons] at hs;obtain ⟨pm,pd,qi⟩:=ih _ ⟨fun r hr=>hd r (List.mem_cons_of_mem q hr),rfl⟩
  have qp:1<=q.natDegree:=by rcases hd q (by simp) with h|h <;> omega
  have qm:q.Monic:=pmn (by rintro rfl;simp at qp);have m1:(q*(aux t).1).Monic:=qm.mul pm;have d1:(q*(aux t).1).natDegree=n:=by rw[qm.natDegree_mul pm,pd];omega
  have lt1:(aux t).2.natDegree< (q*(aux t).1).natDegree:=by rw[d1];rcases qi with ⟨_,h0⟩|⟨_,h'⟩;simp[h0];omega;omega
  have ld:(aux t).2.degree< (q*(aux t).1).degree:=by
   rcases qi with ⟨_,h0⟩|⟨m2,_⟩
   . simp[h0,dgn m1.ne_zero]
   . rw[dgn m2.ne_zero,dgn m1.ne_zero];exact_mod_cast lt1
  exact ⟨m1.add_of_left ld,by change (q*(aux t).1+(aux t).2).natDegree=n;rw[natDegree_add_eq_left_of_degree_lt ld,d1],
   Or.inr ⟨pm,by change (aux t).1.natDegree< n;omega⟩⟩
lemma cmd {n:ℕ} {l:List P2} (hl:IsSeq n l):(cont l).Monic/\(cont l).natDegree=n:=let h:=ap n hl;⟨h.1,h.2.1⟩
lemma cm (x y:ZMod 2):chi (x+y)=chi x*chi y:=by rcases z2c x with rfl|rfl <;> rcases z2c y with rfl|rfl <;> simp[chi,z2s]
lemma ca (x:ZMod 2): |chi x|<=1:=by rcases z2c x with rfl|rfl <;> simp[chi]
lemma rn (n:ℕ) (o:Qn n):0<=r n o:=by unfold r;positivity
lemma r1 (n:ℕ) (o:Qn n):r n o<=1:=by
 unfold r;rw[div_le_one (by exact_mod_cast Fp n)]
 calc |S n o|<=∑ w∈ W n,|chi (pair n o (cont w))|:=abs_sum_le_sum_abs _ _
  _<=∑ _w∈ W n,(1:Y):=sls fun _ _=>ca _
  _=(F n:Y):=by simp[cW]
lemma sci {n:ℕ} (v:Qn n):(∑ o:Qn n,chi (∑ i:Fin n,o i*v i))=if v=0 then (2:Y)^n else 0:=by
 by_cases hv:v=0
 . subst hv;simp[chi]
 . rw[if_neg hv]
   obtain ⟨j,hj⟩:∃ j,v j≠0:=by by_contra h;push Not at h;exact hv (funext h)
   have hj1:v j=1:=(z2c (v j)).resolve_left hj
   let ff:Qn n->Qn n:=fun o=>Function.update o j (o j+1)
   have hi:Function.Involutive ff:=fun o=>by ext k;by_cases hk:k=j;subst hk;simp[ff,add_assoc,z2s];simp[ff,hk]
   let fp:Qn n ≃ Qn n:=hi.toPerm
   have hn:(∑ o:Qn n,chi (∑ i,o i*v i))=-(∑ o:Qn n,chi (∑ i,o i*v i)):=
    calc _=∑ o:Qn n,chi (∑ i,fp o i*v i):=(Equiv.sum_comp fp _).symm
     _=∑ o:Qn n,-chi (∑ i,o i*v i):=scg rfl fun o _=>by
       have hs:(∑ i,fp o i*v i)=(∑ i,o i*v i)+1:=by
        have hd:(∑ i,fp o i*v i)-(∑ i,o i*v i)=∑ i,(fp o i*v i-o i*v i):=(sum_sub_distrib _ _).symm;have h1:(∑ i,(fp o i*v i-o i*v i))=1:=by
         rw[sum_eq_single j]
         . change ff o j*v j-o j*v j=1;simp[ff,hj1]
         . intro k _ hk;change ff o k*v k-o k*v k=0;simp[ff,hk]
         . intro h;exact absurd (mem_univ j) h
        linear_combination hd+h1
       rw[hs,cm];simp[chi]
     _=-_:=sum_neg_distrib _
   linarith
lemma pa (n:ℕ) (o:Qn n) (p q:P2):pair n o (p+q)=pair n o p+pair n o q:=by simp[pair,mul_add,sum_add_distrib]
lemma pv (n:ℕ):(∑ o:Qn n,(S n o)^2)=(2:Y)^n*(a n:Y):=by
 have ha:a n=((W n×ˢ W n).filter fun s=>cont s.1=cont s.2).card:=by unfold a;rw[show {s:List P2×List P2|IsSeq n s.1/\IsSeq n s.2/\cont s.1=cont s.2}=(((W n×ˢ W n).filter fun s=>cont s.1=cont s.2):Set _) by ext ⟨x,y⟩;simp[mW,and_assoc],Set.ncard_coe_finset]
 rw[ha];have ex:(∑ o:Qn n,(S n o)^2)=∑ x∈ W n,∑ y∈ W n,∑ o:Qn n,chi (∑ i:Fin n,o i*(cont x+cont y).coeff i.val):=
  calc _=∑ o:Qn n,∑ x∈ W n,∑ y∈ W n,chi (pair n o (cont x))*chi (pair n o (cont y)):=scg rfl fun o _=>by rw[sq,S,sum_mul_sum]
   _=∑ x∈ W n,∑ y∈ W n,∑ o:Qn n,chi (pair n o (cont x+cont y)):=by
     rw[sum_comm];exact scg rfl fun x _=>by
      rw[sum_comm];exact scg rfl fun y _=>scg rfl fun o _=>by rw[<- cm,<- pa]
   _=_:=rfl
 rw[ex];have hi:∀ x∈ W n,∀ y∈ W n,(∑ o:Qn n,chi (∑ i:Fin n,o i*(cont x+cont y).coeff i.val))=if cont x=cont y then (2:Y)^n else 0:=by
  intro x hx y hy;rw[sci (fun i:Fin n=>(cont x+cont y).coeff i.val)]
  have hf:(fun i:Fin n=>(cont x+cont y).coeff i.val)=0↔cont x=cont y:=by
   have m1:=cmd ((mW n x).mp hx);have m2:=cmd ((mW n y).mp hy)
   constructor
   . intro h0;ext k;by_cases hk:k< n
     . exact z2e (by simpa[coeff_add] using congrFun h0 ⟨k,hk⟩)
     . by_cases he:k=n
       . subst he;rw[show (cont x).coeff k=1 by simpa[m1.2] using m1.1.coeff_natDegree,show (cont y).coeff k=1 by simpa[m2.2] using m2.1.coeff_natDegree]
       . rw[czl (by omega:(cont x).natDegree< k),czl (by omega:(cont y).natDegree< k)]
   . intro he;ext i;simp[he,z2s]
  by_cases h:cont x=cont y
  . rw[if_pos (hf.mpr h),if_pos h]
  . rw[if_neg (mt hf.mp h),if_neg h]
 calc _=∑ x∈ W n,∑ y∈ W n,(if cont x=cont y then (2:Y)^n else 0):=scg rfl fun x hx=>scg rfl fun y hy=>hi x hx y hy
  _=∑ s∈ W n×ˢ W n,(if cont s.1=cont s.2 then (2:Y)^n else 0):=(sum_product (W n) (W n) fun s=>if cont s.1=cont s.2 then (2:Y)^n else 0).symm
  _=(2:Y)^n*(((W n×ˢ W n).filter fun s=>cont s.1=cont s.2).card:Y):=by rw[sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_comm]
lemma rq (n:ℕ):(a n:Y)/((2:Y)^n*(Nat.fib (n+1):Y)^2)=∑ o:Qn n,(r n o)^2:=by
 have hF:(F n:Y)=(2:Y)^n*(Nat.fib (n+1):Y):=by unfold F;push_cast;rfl
 have hp:(0:Y)< (F n:Y):=by exact_mod_cast Fp n
 have h2:(0:Y)< (2:Y)^n:=by positivity
 calc _=((2:Y)^n*(a n:Y))/((F n:Y)^2):=by rw[hF];field_simp
  _=(∑ o:Qn n,(S n o)^2)/((F n:Y)^2):=by rw[pv]
  _=∑ o:Qn n,(S n o)^2/((F n:Y)^2):=sum_div _ _ _
  _=_:=scg rfl fun o _=>by simp[r,div_pow,sq_abs]
lemma cp (n:ℕ) (o:Qn n) (k:ℕ):(pf n o).coeff k=if h:k< n then o ⟨n-1-k,by omega⟩ else 0:=by
 unfold pf polyOfTheta;rw[finsetSum_coeff];by_cases hk:k< n
 . rw[dif_pos hk,sum_eq_single ⟨n-1-k,by omega⟩]
   . simp only[coeff_C_mul,coeff_X_pow];rw[if_pos (by omega:k=n-1-(n-1-k)),mul_one]
   . intro i _ hi;simp only[coeff_C_mul,coeff_X_pow];rw[if_neg (fun he=>hi (by ext;dsimp;omega)),mul_zero]
   . intro h;exact absurd (mem_univ _) h
 . rw[dif_neg hk];exact sum_eq_zero fun i _=>by simp only[coeff_C_mul,coeff_X_pow];rw[if_neg (by omega),mul_zero]
lemma pdl (n:ℕ) (o:Qn n):pf n o=0\/(pf n o).natDegree< n:=by
 by_cases h0:pf n o=0;exact Or.inl h0;right;by_contra hg;push Not at hg
 have hl:((pf n o).coeff (pf n o).natDegree)≠0:=lcz.mpr h0;rw[cp,dif_neg (not_lt.mpr hg)] at hl;exact hl rfl
lemma tp (n:ℕ) (o:Qn n):tP n (pf n o)=o:=by ext i;change (pf n o).coeff (n-1-i.val)=o i;rw[cp,dif_pos (by omega)];congr 1;ext;dsimp;omega
lemma pt (n:ℕ) {f:P2} (hf:f=0\/f.natDegree< n):pf n (tP n f)=f:=by
 ext k;rw[cp];by_cases hk:k< n
 . rw[dif_pos hk];change f.coeff (n-1-(n-1-k))=f.coeff k;congr 1;omega
 . rw[dif_neg hk];rcases hf with rfl|hl;simp;exact (czl (by omega)).symm
lemma mpl (k:ℕ) (p:P2):p∈ polysLt k↔p=0\/p.natDegree< k:=by unfold polysLt;exact ⟨fun hp=>by rcases mI.mp hp with ⟨o,_,rfl⟩;exact pdl k o,fun hp=>mI.mpr ⟨tP k p,mem_univ _,pt k hp⟩⟩
lemma cpl (k:ℕ):(polysLt k).card=2^k:=by unfold polysLt;rw[card_image_of_injective _ fun x y h=>by simpa[tp] using congrArg (tP k) h];simp[Fintype.card_pi,ZMod.card]
lemma cme (L:ℕ):((polysLt (L+1)).filter fun m=>m.Monic/\m.natDegree=L).card<=2^L:=by
 let S:=(polysLt (L+1)).filter fun m=>m.Monic/\m.natDegree=L
 have hs:S.image (·+X^L)⊆ polysLt L:=by
  intro q hq;rcases mI.mp hq with ⟨m,hm,rfl⟩;obtain ⟨_,mo,d⟩:=mF.mp hm;rw[mpl];by_cases h0:m+X^L=0;exact Or.inl h0;right
  have hl:(m+X^L).natDegree<=L:=le_trans (nal _ _) (max_le d.le (by simp));have hc:(m+X^L).coeff L=0:=by rw[coeff_add,coeff_X_pow_self,show m.coeff L=1 by simpa[d] using mo.coeff_natDegree];exact z2s 1
  by_contra hg;push Not at hg;have hne:((m+X^L).coeff (m+X^L).natDegree)≠0:=lcz.mpr h0;rw[le_antisymm hl hg,hc] at hne;exact hne rfl
 calc S.card=(S.image (·+X^L)).card:=(card_image_of_injective S (add_left_injective _)).symm
  _<=(polysLt L).card:=clc hs
  _=2^L:=cpl L
lemma cma (d E K:ℕ) (hK:2<=K):(univ.filter (InMajorArc d E K)).card<=2^(2*E+K+1):=by
 let M:=(polysLt (E+1)).filter fun m=>m.Monic/\m.natDegree=E
 let P:=univ.filter (InMajorArc d E K)
 let fb (m av:P2):=P.filter fun o=>pf d o*m+av*X^d=0\/(pf d o*m+av*X^d).natDegree<=E+K
 have hv:P⊆ M.biUnion fun m=>(polysLt E).biUnion fun av=>fb m av:=by
  intro o ho;rcases (mF.mp ho).2 with ⟨m,av,hm,dm,ham,_,hu⟩;have hu':pf d o*m+av*X^d=0\/(pf d o*m+av*X^d).natDegree<=E+K:=by
   dsimp at hu;split_ifs at hu with h3
   . exact Or.inr hu.2.le
   . rcases hu with h0|hl;exact Or.inl h0;exact Or.inr (le_trans hl (by omega))
  exact mem_biUnion.mpr ⟨m,mF.mpr ⟨(mpl _ _).mpr (Or.inr (by rw[dm];omega)),hm,dm⟩,
   mem_biUnion.mpr ⟨av,(mpl _ _).mpr (by simpa[dm] using (mbs hm).mp ham),mF.mpr ⟨ho,hu'⟩⟩⟩
 have hfb:∀ m∈ M,∀ av∈ polysLt E,(fb m av).card<=2^(K+1):=by
  intro m hm av _;obtain ⟨_,mo,dm⟩:=mF.mp hm;by_cases hn:(fb m av).Nonempty
  . rcases hn with ⟨o0,ho0⟩;have hu0:=(mF.mp ho0).2;let f0:=pf d o0;let g:Qn d->P2:=fun o=>pf d o+f0
    have hs:(fb m av).image g⊆ polysLt (K+1):=by
     intro q hq;rcases mI.mp hq with ⟨o,ho,rfl⟩;have hu:=(mF.mp ho).2;rw[mpl];by_cases g0:g o=0;exact Or.inl g0;right
     have hp:g o*m=(pf d o*m+av*X^d)+(f0*m+av*X^d):=by rw[show (pf d o*m+av*X^d)+(f0*m+av*X^d)=(pf d o+f0)*m+(av*X^d+av*X^d) by ring,pas,add_zero]
     have dl:(g o*m).natDegree<=E+K:=by
      rw[hp];refine le_trans (nal _ _) (max_le ?_ ?_)
      . rcases hu with h0|h;rw[h0];simp;exact h
      . rcases hu0 with h0|h;rw[h0];simp;exact h
     have dm':=dm;rw[ndm g0 mo.ne_zero,dm'] at dl;omega
    calc (fb m av).card=((fb m av).image g).card:=(card_image_of_injective _ fun x y h=>by simpa[tp] using congrArg (tP d) (add_right_cancel h)).symm
     _<=(polysLt (K+1)).card:=clc hs
     _=2^(K+1):=cpl (K+1)
  . rw[not_nonempty_iff_eq_empty.mp hn];simp
 calc P.card<=∑ m∈ M,∑ av∈ polysLt E,(fb m av).card:=le_trans (clc hv) (le_trans card_biUnion_le (sls fun _ _=>card_biUnion_le))
  _<=∑ m∈ M,∑ _av∈ polysLt E,2^(K+1):=sls fun m hm=>sls fun av ha=>hfb m hm av ha
  _=M.card*((polysLt E).card*2^(K+1)):=by simp[sum_const]
  _<=2^E*(2^E*2^(K+1)):=by rw[cpl];exact Nat.mul_le_mul_right _ (cme E)
  _=2^(2*E+K+1):=by rw[<- pow_add,<- pow_add];congr 1;omega
lemma smd {d m:ℕ} {p:P2} (hp:smallMod d m p) (hr:p%ₘ X^d≠0):(p%ₘ X^d).natDegree< d-m:=by
 by_contra hg;push Not at hg;set rm:=p%ₘ X^d;have hl:rm.natDegree< d:=by
  by_cases d0:d=0
  . subst d0;exact absurd (by simp[modByMonic_one]:p%ₘ (X^0:P2)=0) hr
  . simpa[nxp] using natDegree_modByMonic_lt p (mxp d) fun h1=>d0 (by simpa[nxp] using congrArg natDegree h1)
 have hc:rm.coeff rm.natDegree=p.coeff rm.natDegree:=by
  have h1:=congrArg (fun q:P2=>q.coeff rm.natDegree) (mbd p (X^d))
  simp[coeff_add,coeff_X_pow_mul',not_le.mpr hl,↓reduceIte,add_zero] at h1;exact h1
 have hn:rm.coeff rm.natDegree≠0:=lcz.mpr hr;rw[hc,hp rm.natDegree hg hl] at hn;exact hn rfl
lemma aeq {d:ℕ} {f av m D:P2}:X^d*(m*(f*D/ₘ X^d)+av*D)=m*(f*D%ₘ X^d)+(f*m+av*X^d)*D:=by
 apply peq;rw[show X^d*(m*(f*D/ₘ X^d)+av*D)+(m*(f*D%ₘ X^d)+(f*m+av*X^d)*D)=m*(f*D%ₘ X^d+X^d*(f*D/ₘ X^d))+((f*m+av*X^d)+av*X^d)*D by ring,
  mbd _ (X^d),add_assoc (f*m),pas,add_zero,show f*m*D=m*(f*D) by ring,pas]
lemma ai {d E L':ℕ} {f av m D:P2} (dm:m.natDegree=E) (cp:IsCoprime av m) (hll:E< L') (hld:L'<=d)
 (hu:f*m+av*X^d=0\/(f*m+av*X^d).natDegree=d-L') (h0:D≠0) (hd:D.natDegree< E):¬smallMod d E (f*D):=by
 intro hs;set u:=f*m+av*X^d;set q:=f*D/ₘ X^d;set rm:=f*D%ₘ X^d;have hk:X^d*(m*q+av*D)=m*rm+u*D:=aeq;have hl:m*rm+u*D=0\/(m*rm+u*D).natDegree< d:=by
  by_cases z:m*rm+u*D=0;exact Or.inl z;right;refine lt_of_le_of_lt (nal _ _) (max_lt ?_ ?_)
  . by_cases r0:rm=0
    . rw[r0,mul_zero];simp;omega
    . have hr:rm.natDegree< d-E:=smd hs r0;exact lt_of_le_of_lt natDegree_mul_le (by omega)
  . rcases hu with h|hd'
    . rw[show u=0 from h,zero_mul];simp;omega
    . have hu':u.natDegree=d-L':=hd';exact lt_of_le_of_lt natDegree_mul_le (by omega)
 have hz:m*q+av*D=0:=by
  rcases hl with h|hl
  . rw[h] at hk;exact (mul_eq_zero.mp hk).resolve_left (mxp d).ne_zero
  . by_contra ne;rw[<- hk,ndm (mxp d).ne_zero ne,nxp] at hl;omega
 have:=natDegree_le_of_dvd (cp.symm.dvd_of_dvd_mul_left ⟨q,by rw[<- peq hz]⟩) h0;omega
lemma aii {d E L':ℕ} {f av m D:P2} (hm:m.Monic) (dm:m.natDegree=E) (cp:IsCoprime av m) (hll:E< L') (hld:L'<=d)
 (hu:f*m+av*X^d≠0/\(f*m+av*X^d).natDegree=d-L') (h0:D≠0) (hd:D.natDegree< L'):¬smallMod d L' (f*D):=by
 intro hs;set u:=f*m+av*X^d;set q:=f*D/ₘ X^d;set rm:=f*D%ₘ X^d;have hk:X^d*(m*q+av*D)=m*rm+u*D:=aeq;have hr:rm=0\/rm.natDegree< d-L':=by by_cases z:rm=0;exact Or.inl z;exact Or.inr (smd hs z)
 have hl:(m*rm+u*D).natDegree< d:=lt_of_le_of_lt (nal _ _) (max_lt
  (by rcases hr with z|h
      . rw[z,mul_zero];simp;omega
      . exact lt_of_le_of_lt natDegree_mul_le (by omega))
  (by have hu':u.natDegree=d-L':=hu.2;exact lt_of_le_of_lt natDegree_mul_le (by omega)))
 have hz:m*q+av*D=0:=by by_contra ne;rw[<- hk,ndm (mxp d).ne_zero ne,nxp] at hl;omega
 have he:m*rm=u*D:=by rw[hz,mul_zero] at hk;exact peq hk.symm
 have hLl:=natDegree_le_of_dvd (cp.symm.dvd_of_dvd_mul_left ⟨q,by rw[<- peq hz]⟩) h0;have rn:rm≠0:=right_ne_zero_of_mul (he ▸ mul_ne_zero hu.1 h0);have de:=congrArg natDegree he;rw[ndm hm.ne_zero rn,dm,ndm hu.1 h0,hu.2] at de;rcases hr with z|h
 . exact rn z
 . omega
lemma lnv {α:Type*} (P:Finset α) (g:α->Y) (A:Y) (I:ℕ) (_:0<=A)
 (hf0:∀ x∈ P,0<=g x) (hf1:∀ x∈ P,g x<=1)
 (hsub:∀ Z⊆ P,(∑ x∈ Z,g x)<=A*√Z.card) (hP:(P.card:Y)<=(4:Y)^I*A^2):
 (∑ x∈ P,(g x)^2)<=((4*I+5:ℕ):Y)*A^2:=by
 let b (V:ℕ):Y:=((2:Y)^V)⁻¹
 have b2:∀ V:ℕ,(b V)^2*(4:Y)^V=1:=fun V=>by
  simp only[b];rw[inv_pow,<- pwM,mul_comm V 2,pwM,show (2:Y)^2=4 by norm_num]
  exact inv_mul_cancel₀ (by positivity)
 let Z (V:ℕ):=P.filter fun x=>b V<=g x/\g x<=2*b V
 let Zr:=P.filter fun x=>g x< b I
 have hZ:∀ V:ℕ,(∑ x∈ Z V,(g x)^2)<=4*A^2:=fun V=>by
  have hp:(0:Y)< (2:Y)^V:=by positivity
  have hlo:b V*(Z V).card<=A*√(Z V).card:=by
   calc _=∑ _x∈ Z V,b V:=by simp[mul_comm]
    _<=∑ x∈ Z V,g x:=sls fun x hx=>(mF.mp hx).2.1
    _<=_:=hsub _ (fss _ _)
  have hc:((Z V).card:Y)<=(4:Y)^V*A^2:=by
   by_cases h0:(Z V).card=0;. simp[h0];positivity
   . have sp:0< √(Z V).card:=sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h0)
     have h1:√(Z V).card^2<=(2:Y)^V*A*√(Z V).card:=by rw[sq_sqrt (Nat.cast_nonneg _)];have:=mlm hlo hp.le;simp only[b] at this;field_simp at this;linarith
     have hm:√(Z V).card<=(2:Y)^V*A:=by nlinarith
     calc _=√(Z V).card^2:=(sq_sqrt (Nat.cast_nonneg _)).symm
      _<=((2:Y)^V*A)^2:=by gcongr
      _=(4:Y)^V*A^2:=by rw[mpp,<- pwM,mul_comm V 2,pwM];norm_num
  calc _<=∑ _x∈ Z V,(2*b V)^2:=sls fun x hx=>pll (hf0 x (mF.mp hx).1) (mF.mp hx).2.2 2
   _=(2*b V)^2*(Z V).card:=by simp[mul_comm]
   _<=(2*b V)^2*((4:Y)^V*A^2):=by gcongr
   _=4*((b V)^2*(4:Y)^V)*A^2:=by ring
   _=4*A^2:=by rw[b2 V];ring
 have hZr:(∑ x∈ Zr,(g x)^2)<=A^2:=
  calc _<=∑ _x∈ Zr,(b I)^2:=sls fun x hx=>pll (hf0 x (mF.mp hx).1) (mF.mp hx).2.le 2
   _=(b I)^2*(Zr.card:Y):=by simp[mul_comm]
   _<=(b I)^2*(P.card:Y):=mlm (by exact_mod_cast card_filter_le P _) (sq_nonneg _)
   _<=(b I)^2*((4:Y)^I*A^2):=by gcongr
   _=((b I)^2*(4:Y)^I)*A^2:=by ring
   _=A^2:=by rw[b2 I];ring
 have hpt:∀ x∈ P,(g x)^2<=(∑ V∈ range (I+1),if x∈ Z V then (g x)^2 else 0)+(if x∈ Zr then (g x)^2 else 0):=by
  intro x hx;have t1:0<=∑ V∈ range (I+1),if x∈ Z V then (g x)^2 else 0:=snn fun _ _=>by split_ifs <;> positivity
  have t2:0<=if x∈ Zr then (g x)^2 else 0:=by split_ifs <;> positivity
  by_cases hr:g x< b I
  . have hm:x∈ Zr:=mF.mpr ⟨hx,hr⟩;simp only[hm,↓reduceIte];linarith
  . push Not at hr
    let k:=Nat.find (⟨I,le_rfl,hr⟩:∃ k,k<=I/\b k<=g x)
    have hk:=Nat.find_spec (⟨I,le_rfl,hr⟩:∃ k,k<=I/\b k<=g x);have hi:g x<=2*b k:=by
     by_cases k0:k=0
     . rw[k0];simp only[b,pow_zero,inv_one,mul_one];linarith [hf1 x hx]
     . have hlt:g x< b (k-1):=by have:=Nat.find_min (⟨I,le_rfl,hr⟩:∃ k,k<=I/\b k<=g x) (by omega:k-1< k);push Not at this;exact this (by omega)
       have he:b (k-1)=2*b k:=by
        simp only[b];conv_rhs=>rw[show k=(k-1)+1 by omega,pow_succ]
        rw[mul_comm,mul_inv,mul_assoc];norm_num
       linarith
    have hm:x∈ Z k:=mF.mpr ⟨hx,hk.2,hi⟩;have hl:(g x)^2<=∑ V∈ range (I+1),if x∈ Z V then (g x)^2 else 0:=
     calc _=(if x∈ Z k then (g x)^2 else 0):=by simp[hm]
      _<=_:=single_le_sum (f:=fun V=>if x∈ Z V then (g x)^2 else 0) (fun _ _=>by split_ifs <;> positivity) (mem_range.mpr (by omega))
    linarith
 have hc:(∑ x∈ P,(g x)^2)<=(∑ V∈ range (I+1),∑ x∈ Z V,(g x)^2)+(∑ x∈ Zr,(g x)^2):=
  calc _<=∑ x∈ P,((∑ V∈ range (I+1),if x∈ Z V then (g x)^2 else 0)+(if x∈ Zr then (g x)^2 else 0)):=sls hpt
   _=(∑ V∈ range (I+1),∑ x∈ P,if x∈ Z V then (g x)^2 else 0)+(∑ x∈ P,if x∈ Zr then (g x)^2 else 0):=by rw[sum_add_distrib,sum_comm]
   _=_:=by
    have fe:∀ T⊆ P,(∑ x∈ P,if x∈ T then (g x)^2 else 0)=∑ x∈ T,(g x)^2:=fun T hT=>by rw[sum_ite_mem,inter_eq_right.mpr hT]
    rw[fe Zr (fss _ _)];congr 1;exact scg rfl fun V _=>fe (Z V) (fss _ _)
 have hm:(∑ V∈ range (I+1),∑ x∈ Z V,(g x)^2)<=((I+1:ℕ):Y)*(4*A^2):=
  calc _<=∑ _ν∈ range (I+1),4*A^2:=sls fun V _=>hZ V
   _=_:=by simp
 push_cast at hm ⊢;linarith
def Cv (d:ℕ) (o:Qn d) (m av:P2) (ol:Option ℕ):Prop:=
 m.Monic/\m.natDegree<=d/2/\av%ₘ m=av/\IsCoprime av m /\
 match ol with
|none=>pf d o*m+av*X^d=0
|some L'=>m.natDegree< L'/\d/2< L'/\L'<=d/\pf d o*m+av*X^d≠0/\(pf d o*m+av*X^d).natDegree=d-L'
lemma ec (d:ℕ) (o:Qn d):∃ m av ol,Cv d o m av ol:=by
 have lp:∀ (k:ℕ) (r0 r1 p0 p1 q0 q1:P2),r1.natDegree<=k->r0≠0 ->
  p0*X^d+q0*pf d o=r0->p1*X^d+q1*pf d o=r1->p0*q1+p1*q0=1->q1.Monic ->
  (q0=0\/q0.natDegree< q1.natDegree)->(r1=0\/r1.natDegree< r0.natDegree)->q1.natDegree<=d/2->r0.natDegree+q1.natDegree=d ->
  ∃ m av ol,Cv d o m av ol:=by
  intro k;induction k using Nat.strong_induction_on with
 |h k ih=>
   intro r0 r1 p0 p1 q0 q1 hk hr0 h0 h1 hdt q1m q0l r1l q1l hsm;have hf:=pdl d o;have hm:p1%ₘ q1=p1:=by
    rw[mbs q1m];by_cases p10:p1=0;exact Or.inl p10;right
    have dp:0< d:=by
     by_contra z;push Not at z;have d0:d=0:=by omega
     have f0:pf d o=0:=hf.resolve_right (by omega);have r0':r1=0:=by
      rcases r1l with h|h
      . exact h
      . omega
     rw[f0,r0',d0,pow_zero,mul_one,mul_zero,add_zero] at h1;exact p10 h1
    have px:p1*X^d=r1+q1*pf d o:=peq (by rw[show p1*X^d+(r1+q1*pf d o)=(p1*X^d+q1*pf d o)+r1 by ring,h1,pas])
    have dl:(p1*X^d).natDegree< q1.natDegree+d:=by
     rw[px];refine lt_of_le_of_lt (nal _ _) (max_lt ?_ ?_)
     . rcases r1l with z|l
       . rw[z];simp;omega
       . exact lt_of_lt_of_le l (by omega)
     . rcases hf with z|l
       . rw[z,mul_zero];simp;omega
       . have:=natDegree_mul_le (p:=q1) (q:=pf d o);omega
    rw[ndm p10 (mxp d).ne_zero,nxp] at dl;omega
   by_cases r10:r1=0
   . exact ⟨q1,p1,none,q1m,q1l,hm,⟨q0,p0,by linear_combination hdt⟩,by rw[mul_comm (pf d o) q1,add_comm,h1,r10]⟩
   . have lr:r1.natDegree< r0.natDegree:=r1l.resolve_left r10;have r1m:r1.Monic:=pmn r10
     set st:=r0/ₘ r1;set r2:=r0%ₘ r1;set p2:=st*p1+p0;set q2:=st*q1+q0;have hd:r2+r1*st=r0:=mbd r0 r1;have r2l:r2=0\/r2.natDegree< r1.natDegree:=by
      by_cases e1:r1=1
      . left;subst e1;simp[r2,modByMonic_one]
      . exact Or.inr (natDegree_modByMonic_lt r0 r1m e1)
     have sn:st≠0:=fun z=>by rw[z,mul_zero,add_zero] at hd;rcases r2l with x|y;rw[x] at hd;exact hr0 hd.symm;rw[hd] at y;omega
     have sd:st.natDegree=r0.natDegree-r1.natDegree:=by
      have dr:r2.natDegree< (r1*st).natDegree:=by
       by_cases z:r2=0
       . rw[z];simp;rw[z,zero_add] at hd;rw[hd];omega
       . have l2:=r2l.resolve_left z;rw[ndm r1m.ne_zero sn]
         by_cases sp:st.natDegree=0
         . exfalso;have:=hd ▸ nal r2 (r1*st);rw[ndm r1m.ne_zero sn,sp,add_zero] at this;omega
         . omega
      have he:=natDegree_add_eq_right_of_natDegree_lt dr;rw[hd,ndm r1m.ne_zero sn] at he;omega
     have dt2:p1*q2+p2*q1=1:=by rw[show p1*q2+p2*q1=(p0*q1+p1*q0)+(st*p1*q1+st*p1*q1) by simp only[p2,q2];ring,pas,add_zero,hdt]
     have l2:p2*X^d+q2*pf d o=r2:=by
      rw[show p2*X^d+q2*pf d o=st*(p1*X^d+q1*pf d o)+(p0*X^d+q0*pf d o) by simp only[p2,q2];ring,h1,h0,mul_comm st r1]
      exact peq (by rw[show r1*st+r0+r2=(r2+r1*st)+r0 by ring,hd,pas])
     have mm:(st*q1).Monic:=(pmn sn).mul q1m;have md:(st*q1).natDegree=st.natDegree+q1.natDegree:=ndm sn q1m.ne_zero;have qdl:q0.degree< (st*q1).degree:=by
      rcases q0l with z|lq
      . rw[z,degree_zero,dgn mm.ne_zero];exact WithBot.bot_lt_coe _
      . by_cases z:q0=0
        . rw[z,degree_zero,dgn mm.ne_zero];exact WithBot.bot_lt_coe _
        . rw[dgn z,dgn mm.ne_zero];exact_mod_cast (by omega:q0.natDegree< (st*q1).natDegree)
     have q2m:q2.Monic:=mm.add_of_left qdl;have q2d:q2.natDegree=d-r1.natDegree:=by change (st*q1+q0).natDegree=_;rw[natDegree_add_eq_left_of_degree_lt qdl];omega
     by_cases hs:d/2< q2.natDegree
     . exact ⟨q1,p1,some (q2.natDegree),q1m,q1l,hm,⟨q2,p2,by linear_combination dt2⟩,by omega,hs,by omega,
        by rw[mul_comm (pf d o) q1,add_comm,h1];exact r10,by rw[mul_comm (pf d o) q1,add_comm,h1];omega⟩
     . push Not at hs
       by_cases r20:r2=0
       . have rp:0< r1.natDegree:=by
          by_contra z;push Not at z;have e1:=eq_one_of_monic_natDegree_zero r1m (by omega);rw[e1] at q2d;simp at q2d;omega
         exact ih 0 (by omega) r1 r2 p1 p2 q1 q2 (by simp[r20]) r10 h1 l2 dt2 q2m (Or.inr (by omega)) (Or.inl r20) hs (by omega)
       . exact ih (r2.natDegree) (by have:=r2l.resolve_left r20;omega) r1 r2 p1 p2 q1 q2 le_rfl r10 h1 l2 dt2 q2m (Or.inr (by omega)) (Or.inr (r2l.resolve_left r20)) hs (by omega)
 exact lp d (X^d) (pf d o) 1 0 0 1 (by rcases pdl d o with z|l;simp[z];omega) (mxp d).ne_zero
  (by simp) (by simp) (by simp) monic_one (Or.inl rfl) (by simpa[nxp] using pdl d o) (by simp) (by simp)
noncomputable def sM (d:ℕ) (o:Qn d):P2:=(ec d o).choose
noncomputable def sA (d:ℕ) (o:Qn d):P2:=(ec d o).choose_spec.choose
noncomputable def sO (d:ℕ) (o:Qn d):Option ℕ:=(ec d o).choose_spec.choose_spec.choose
lemma sS (d:ℕ) (o:Qn d):Cv d o (sM d o) (sA d o) (sO d o):=(ec d o).choose_spec.choose_spec.choose_spec
noncomputable def sL (d:ℕ) (o:Qn d): ℕ:=(sM d o).natDegree
noncomputable def sK (d:ℕ) (o:Qn d): ℕ:=match sO d o with |none=>2|some L'=>max 2 (d-sL d o-L')
lemma sI (d:ℕ) (o:Qn d):InMajorArc d (sL d o) (sK d o) o:=by
 have hs:=sS d o;refine ⟨sM d o,sA d o,hs.1,rfl,hs.2.2.1,hs.2.2.2.1,?_⟩;have h5:=hs.2.2.2.2;rw[show sK d o=match sO d o with |none=>2|some L'=>max 2 (d-(sM d o).natDegree-L') from rfl]
 change (let K:=match sO d o with |none=>2|some L'=>max 2 (d-(sM d o).natDegree-L')
  let u:=pf d o*sM d o+sA d o*X^d
  if 3<=K then u≠0/\u.natDegree=(sM d o).natDegree+K else u=0\/u.natDegree<=(sM d o).natDegree+2)
 cases ho:sO d o with
|none=>rw[ho] at h5;simp[h5]
|some L' =>
  rw[ho] at h5;dsimp;by_cases h3:3<=max 2 (d-(sM d o).natDegree-L')
  . rw[if_pos h3];exact ⟨h5.2.2.2.1,by rw[h5.2.2.2.2,max_eq_right (by omega)];omega⟩
  . rw[if_neg h3];right;rw[h5.2.2.2.2];omega
lemma mbx {d M E K:ℕ} {o:Qn d} (hLM:E< M) (hK2:2<=K) (hKM:K< M) (ha:InMajorArc d E K o):o∈ BoxFinset d M:=by
 rcases ha with ⟨m,av,hm,dm,ham,cp,hu⟩
 set f:=pf d o;set u:=f*m+av*X^d;set q:=(av*X^d)/ₘ m;set rm:=(av*X^d)%ₘ m;set b:=f+q;have hd:rm+m*q=av*X^d:=mbd _ m;have hbm:b*m=u+rm:=peq (by rw[show b*m+(u+rm)=(rm+m*q)+av*X^d+(f*m+f*m) by simp only[b,u];ring,hd,pas,pas,add_zero])
 have hul:u=0\/u.natDegree<=E+K:=by dsimp at hu;split_ifs at hu with h3;exact Or.inr hu.2.le;rcases hu with h0|hl;exact Or.inl h0;exact Or.inr (le_trans hl (by omega))
 have hrl:rm=0\/rm.natDegree< E:=by
  by_cases z:rm=0;exact Or.inl z;right
  rw[<- dm];exact natDegree_modByMonic_lt _ hm fun h1=>z (by subst h1;simp[rm,modByMonic_one])
 have hb:b∈ polysLt M:=by
  rw[mpl];by_cases z:b=0;exact Or.inl z;right
  have dl:(b*m).natDegree< E+M:=by
   rw[hbm];refine lt_of_le_of_lt (nal _ _) (max_lt ?_ ?_)
   . rcases hul with h0|h;rw[h0];simp;omega;omega
   . rcases hrl with h0|h;rw[h0];simp;omega;omega
  rw[ndm z hm.ne_zero,dm] at dl;omega
 have ht:(m,av,b)∈ BoxTuple M:=mem_biUnion.mpr ⟨m,mF.mpr ⟨(mpl _ _).mpr (Or.inr (by omega)),hm⟩,
  mem_biUnion.mpr ⟨av,mF.mpr ⟨(mpl _ _).mpr ((mbs hm).mp ham),cp⟩,mI.mpr ⟨b,hb,rfl⟩⟩⟩
 refine mI.mpr ⟨(m,av,b),ht,?_⟩;have bp:boxPoly d (m,av,b)=f:=by change q+(f+q)=f;rw[add_comm f q,<- add_assoc,pas,zero_add]
 simp[boxTheta,bp,f,tp]
lemma pbn {x:Y} (hx:0<=x) (n:ℕ):1+(n:Y)*x<=(1+x)^n:=by
 induction n with
|zero=>simp
|succ n ih=>push_cast;calc _<=(1+(n:Y)*x)*(1+x):=by nlinarith [sq_nonneg x]
                _<=(1+x)^n*(1+x):=by gcongr
                _=_:=by ring
lemma lmp {c:Y} (hc:1<=c) (n:ℕ):((n+1:ℕ):Y)*(c/(c+1))^n<=c:=by
 have hb:=pbn (x:=1/c) (by positivity) n;have h1:((n+1:ℕ):Y)<=c*((c+1)/c)^n:=by
  rw[show (c+1)/c=1+1/c by field_simp];push_cast
  have hn:(n:Y)*(1/c)*c=n:=by field_simp
  nlinarith
 calc _<=(c*((c+1)/c)^n)*(c/(c+1))^n:=by gcongr
  _=c*(((c+1)/c)*(c/(c+1)))^n:=by rw[mul_assoc,<- mpp]
  _=c:=by rw[show ((c+1)/c)*(c/(c+1))=1 by field_simp,one_pow,mul_one]
lemma gis {q:Y} (h0:0<=q) (h1:q< 1) (M d:ℕ):(∑ k∈ Ico M d,q^k)<=q^M/(1-q):=by
 rw[le_div_iff₀ (by linarith:0< 1-q)];by_cases hm:M<=d
 . have hg:∀ t:ℕ,(∑ k∈ Ico M (M+t),q^k)*(1-q)=q^M-q^(M+t):=fun t=>by
    induction t with
   |zero=>simp
   |succ t ih=>rw[show M+(t+1)=(M+t)+1 by omega,sum_Ico_succ_top (by omega:M<=M+t),add_mul,ih];ring
   have h:=hg (d-M);rw[show M+(d-M)=d by omega] at h;linarith [pow_nonneg h0 d]
 . rw[Ico_eq_empty_of_le (by omega:d<=M)];simp;positivity
lemma rab {d m:ℕ} (hm:3*d<=8*m):(5/4:Y)^d/(2:Y)^m<=(97/100:Y)^d:=by
 apply le_of_pow_le_pow_left₀ (by norm_num:8≠0) (by positivity);rw[div_pow,<- pwM,<- pwM,mul_comm d 8,pwM,show (2:Y)^(m*8)=(2:Y)^(8*m) by rw[mul_comm]]
 calc ((5/4:Y)^8)^d/(2:Y)^(8*m)<=((5/4:Y)^8)^d/(2:Y)^(3*d):=by gcongr;norm_num
  _=((5/4:Y)^8/8)^d:=by rw[pwM,<- div_pow];norm_num
  _<=((97/100:Y)^8)^d:=by gcongr;norm_num
  _=((97/100:Y)^d)^8:=by rw[<- pwM,<- pwM,mul_comm 8 d]
noncomputable abbrev abT (d:ℕ):Y:=((8*d+5:ℕ):Y)*103*(97/100:Y)^d
noncomputable abbrev KC:Y:=2638*8*18*6
lemma cl2' (hPc:PropPcoin) {d Ls:ℕ} (Z:Finset (Qn d)) (h4:4<=Ls)
 (hs:max ((d+Ls+2)/2) (d+1-Ls/2)<=d-1)
 (ha:∀ o∈ Z,∀ D:P2,D≠0->D.natDegree< Ls->¬smallMod d Ls (pf d o*D))
 (m:ℕ) (hm:3*d<=8*m) (h2s:2*max ((d+Ls+2)/2) (d+1-Ls/2)+2<=2*d+5-m):
 (∑ o∈ Z,(r d o)^2)<=abT d:=by
 set s:=max ((d+Ls+2)/2) (d+1-Ls/2);set A:=(2:Y)^(s+1)*√2/√(F d:Y);have hFp:(0:Y)< (F d:Y):=by exact_mod_cast Fp d
 have hAs:A^2=2*(4:Y)^(s+1)/(F d:Y):=by simp[A,div_pow,mpp,sq_sqrt (by norm_num:(0:Y)<=2),sq_sqrt hFp.le];rw[<- pwM,mul_comm (s+1) 2,pwM];norm_num;ring
 have hPl:(Z.card:Y)<=(4:Y)^(2*d)*A^2:=by
  have hZ:(Z.card:Y)<=(2:Y)^d:=by exact_mod_cast (by simpa[Fintype.card_pi,ZMod.card] using card_le_univ Z:Z.card<=2^d)
  have hAl:(1:Y)/(4:Y)^d<=A^2:=by rw[hAs];exact div_le_div₀ (by norm_num) (by linarith [one_le_pow₀ (by norm_num:(1:Y)<=4) (n:=s+1)]) hFp (by exact_mod_cast F4 d)
  calc _<=(2:Y)^d:=hZ
   _<=(4:Y)^d:=pll (by norm_num) (by norm_num) d
   _=(4:Y)^(2*d)*(1/(4:Y)^d):=by rw[show 2*d=d+d by omega,pow_add];field_simp
   _<=_:=by gcongr
 have hn:=lnv Z (r d) A (2*d) (by positivity) (fun o _=>rn d o) (fun o _=>r1 d o)
  (fun Z' hZ' =>hPc d Ls Z' h4 hs fun o ho=>ha o (hZ' ho)) hPl
 have hAh:A^2<=103*(97/100:Y)^d:=by
  rw[hAs];have hnm:(2:Y)*(4:Y)^(s+1)<=64*(4:Y)^d/(2:Y)^m:=by
   rw[show (4:Y)^(s+1)=(2:Y)^(2*s+2) by rw[show (4:Y)=2^2 by norm_num,<- pwM,show 2*(s+1)=2*s+2 by omega],
       show (4:Y)^d=(2:Y)^(2*d) by rw[show (4:Y)=2^2 by norm_num,<- pwM]]
   calc _<=(2:Y)*(2:Y)^(2*d+5-m):=by gcongr;norm_num
    _=(2:Y)^(2*d+6-m):=by rw[<- pow_succ'];congr 1;omega
    _=(2:Y)^(2*d+6)/(2:Y)^m:=by rw[eq_div_iff (by positivity:(2:Y)^m≠0),<- pow_add];congr 1;omega
    _=_:=by rw[pow_add];ring
  calc _<=(64*(4:Y)^d/(2:Y)^m)/((5/8:Y)*(16/5)^d):=div_le_div₀ (by positivity) hnm (by positivity) (Frl d)
   _=(512/5:Y)*((5/4:Y)^d/(2:Y)^m):=by rw[<- show (4:Y)^d/(16/5)^d=(5/4)^d by rw[<- div_pow];norm_num];ring
   _<=_:=by gcongr;norm_num;exact rab hm
 calc _<=((4*(2*d)+5:ℕ):Y)*A^2:=hn
  _=((8*d+5:ℕ):Y)*A^2:=by congr 1;push_cast;ring
  _<=((8*d+5:ℕ):Y)*(103*(97/100)^d):=by gcongr
  _=_:=by simp[abT];ring
lemma ml2' (hPM:PropPM) {d E K:ℕ} (hK:2<=K) (hl:(2*E+K+2)+(if 3<=K then (K-1)/2 else 0)+E/2+2<=d):
 (∑ o∈ univ.filter (InMajorArc d E K),(r d o)^2)<=KC*(19/20:Y)^E*(7/8:Y)^K:=by
 set s:=2*E+K+2;set t:=E/2;set j:=if 3<=K then (K-1)/2 else 0
 set P:=univ.filter (InMajorArc d E K);set A:=3*(2:Y)^(s+1)/√((F (s-1):Y)*(F (j+t):Y));have p1:(0:Y)< (F (s-1):Y):=by exact_mod_cast Fp (s-1)
 have p2:(0:Y)< (F (j+t):Y):=by exact_mod_cast Fp (j+t)
 have hAs:A^2=9*(2:Y)^(2*s+2)/((F (s-1):Y)*(F (j+t):Y)):=by simp[A,div_pow,mpp];rw[<- pwM,show (s+1)*2=2*s+2 by omega];norm_num
 have hAh:A^2<=2638*(9/10:Y)^E*(3/4:Y)^K:=by
  apply le_of_pow_le_pow_left₀ (by norm_num:2≠0) (by positivity);rw[hAs,div_pow,mpp,<- pwM]
  let u:Y:=16/5
  have hjt:E+K<=2*(j+t)+3:=by dsimp[j,t];split_ifs <;> omega
  have hdg:((5/8:Y)*u^(s-1))^2*((5/8)^2*u^(E+K)/u^3)<=((F (s-1):Y)*(F (j+t):Y))^2:=by
   rw[mpp (F (s-1):Y)];have f1:=pll (by positivity) (Frl (s-1)) 2;have f2:=pll (by positivity) (Frl (j+t)) 2;rw[mpp,<- pwM,mul_comm (j+t) 2] at f2;have hp:u^(E+K)/u^3<=u^(2*(j+t)):=by rw[div_le_iff₀ (by positivity),<- pow_add];exact pow_le_pow_right₀ (by norm_num [u]) hjt
   exact mul_le_mul f1 (by calc _=(5/8)^2*(u^(E+K)/u^3):=by ring
     _<=(5/8)^2*u^(2*(j+t)):=by gcongr
     _<=_:=f2) (by positivity) (by positivity)
  calc _<=(9:Y)^2*(2:Y)^((2*s+2)*2)/(((5/8:Y)*u^(s-1))^2*((5/8)^2*u^(E+K)/u^3)):=div_le_div_of_nonneg_left (by positivity) (by positivity) hdg
   _=(81*(64/25:Y)^2*(2:Y)^12*u)*(2^8/u^5)^E*(2^4/u^3)^K:=by
    rw[show s-1=2*E+K+1 by dsimp[s],show (2*s+2)*2=8*E+4*K+12 by dsimp[s];omega,
        pow_add,mpp (5/8:Y),<- pwM u (2*E+K+1) 2,
        show u^((2*E+K+1)*2)=(u^4)^E*(u^2)^K*u^2 by rw[<- pwM,<- pwM,<- pow_add,<- pow_add];congr 1;omega,
        show (2:Y)^(8*E+4*K)=(2^8)^E*(2^4)^K by rw[<- pwM,<- pwM,<- pow_add],
        div_pow (2^8) (u^5),div_pow (2^4) (u^3),<- pwM u 5,<- pwM u 3,
        show u^(5*E)=(u^4)^E*u^E by rw[<- pwM,<- pow_add];congr 1;omega,
        show u^(3*K)=(u^2)^K*u^K by rw[<- pwM,<- pow_add];congr 1;omega,
        pow_add u E K]
    field_simp;ring
   _<=(2638:Y)^2*((9/10)^2)^E*((3/4)^2)^K:=
    mul_le_mul (mul_le_mul (by norm_num [u]) (pll (by positivity) (by norm_num [u]) E) (by positivity) (by positivity))
     (pll (by positivity) (by norm_num [u]) K) (by positivity) (by positivity)
   _=_:=by rw[mpp,mpp,<- pwM,<- pwM,<- pwM,<- pwM,mul_comm 2 E,mul_comm 2 K]
 have hAl:(1:Y)/(2:Y)^(E+K)<=A^2:=by
  rw[hAs];have hd:(F (s-1):Y)*(F (j+t):Y)<=(2:Y)^(2*(s-1)+2*(j+t)):=
   calc _<=(4:Y)^(s-1)*(4:Y)^(j+t):=mul_le_mul (by exact_mod_cast F4 _) (by exact_mod_cast F4 _) p2.le (by positivity)
    _=_:=by rw[show (4:Y)=2^2 by norm_num,<- pwM,<- pwM,<- pow_add]
  have he:2*(s-1)+2*(j+t)<=(2*s+2)+(E+K):=by dsimp[s,j,t];split_ifs <;> omega
  calc _<=9/(2:Y)^(E+K):=by gcongr;norm_num
   _=9*(2:Y)^(2*s+2)/(2:Y)^((2*s+2)+(E+K)):=by rw[pow_add (2:Y) (2*s+2)];field_simp
   _<=9*(2:Y)^(2*s+2)/(2:Y)^(2*(s-1)+2*(j+t)):=by gcongr;norm_num
   _<=_:=div_le_div_of_nonneg_left (by positivity) (mul_pos p1 p2) hd
 have hPl:(P.card:Y)<=(4:Y)^(2*E+K+1)*A^2:=by
  calc _<=(2:Y)^(2*E+K+1):=by exact_mod_cast cma d E K hK
   _<=(2:Y)^(3*E+K+2):=pow_le_pow_right₀ (by norm_num) (by omega)
   _=(4:Y)^(2*E+K+1)*(1/(2:Y)^(E+K)):=by rw[show (4:Y)=2^2 by norm_num,<- pwM,show 2*(2*E+K+1)=(3*E+K+2)+(E+K) by omega,pow_add (2:Y) (3*E+K+2) (E+K)];field_simp
   _<=_:=by gcongr
 have hn:=lnv P (r d) A (2*E+K+1) (by positivity) (fun o _=>rn d o) (fun o _=>r1 d o)
  (fun Z' hZ' =>hPM d E K Z' hK hl fun o ho=>(mF.mp (hZ' ho)).2) hPl
 have hli:((4*(2*E+K+1)+5:ℕ):Y)<=8*((E+1:ℕ):Y)*((K+1:ℕ):Y):=by exact_mod_cast (by nlinarith:4*(2*E+K+1)+5<=8*(E+1)*(K+1))
 calc _<=((4*(2*E+K+1)+5:ℕ):Y)*A^2:=hn
  _<=(8*((E+1:ℕ):Y)*((K+1:ℕ):Y))*(2638*(9/10)^E*(3/4)^K):=by gcongr
  _=2638*8*(((E+1:ℕ):Y)*(18/19)^E)*(((K+1:ℕ):Y)*(6/7)^K)*(19/20)^E*(7/8)^K:=by
   rw[show (9/10:Y)^E=(18/19)^E*(19/20)^E by rw[<- mpp];norm_num,
       show (3/4:Y)^K=(6/7)^K*(7/8)^K by rw[<- mpp];norm_num];ring
  _<=_:=by
   have h1:((E+1:ℕ):Y)*(18/19)^E<=18:=by simpa[show (18:Y)/(18+1)=18/19 by norm_num] using lmp (c:=18) (by norm_num) E
   have h2:((K+1:ℕ):Y)*(6/7)^K<=6:=by simpa[show (6:Y)/(6+1)=6/7 by norm_num] using lmp (c:=6) (by norm_num) K
   dsimp[KC];gcongr
lemma slf {d:ℕ} {ι:Type} (T:Finset (Qn d)) (I:Finset ι) (R:ι->Finset (Qn d)):
 (∑ o∈ T,∑ x∈ I,if o∈ R x then (r d o)^2 else 0)<=∑ x∈ I,∑ o∈ R x,(r d o)^2:=by
 rw[sum_comm];exact sls fun x _=>by rw[sum_ite_mem];exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _=>sq_nonneg _
lemma sgl {d:ℕ} {ι:Type} (I:Finset ι) (R:ι->Finset (Qn d)) (k:ι) (o:Qn d) (hk:k∈ I) (ho:o∈ R k):
 (r d o)^2<=∑ x∈ I,if o∈ R x then (r d o)^2 else 0:=
 calc _=(if o∈ R k then (r d o)^2 else 0):=by simp[ho]
  _<=_:=single_le_sum (f:=fun x=>if o∈ R x then (r d o)^2 else 0) (fun _ _=>by split_ifs <;> positivity) hk
lemma spg (a1 a2 b1 b2:ℕ) (q1 q2:Y) (h1:0<=q1) (h1':q1< 1) (h2:0<=q2) (h2':q2< 1):
 (∑ p∈ Ico a1 a2×ˢ Ico b1 b2,KC*q1^p.1*q2^p.2)<=KC*(q1^a1/(1-q1))*(q2^b1/(1-q2)):=by
 rw[sum_product];have hi:∀ x∈ Ico a1 a2,∑ y∈ Ico b1 b2,KC*q1^x*q2^y<=KC*q1^x*(q2^b1/(1-q2)):=fun x _=>by
  rw[<- mul_sum];exact mlm (gis h2 h2' b1 b2) (by positivity)
 calc _<=∑ x∈ Ico a1 a2,KC*q1^x*(q2^b1/(1-q2)):=sls hi
  _=KC*(q2^b1/(1-q2))*∑ x∈ Ico a1 a2,q1^x:=by rw[mul_sum];exact scg rfl fun _ _=>by ring
  _<=KC*(q2^b1/(1-q2))*(q1^a1/(1-q1)):=by gcongr;exact gis h1 h1' a1 a2
  _=_:=by ring
lemma abS {d:ℕ} (I:Finset ℕ) (R:ℕ->Finset (Qn d)) (hI:I⊆ Icc 1 d) (hR:∀ x∈ I,(∑ o∈ R x,(r d o)^2)<=abT d):
 (∑ x∈ I,∑ o∈ R x,(r d o)^2)<=(d:Y)*abT d:=by
 have hc:I.card<=d:=le_trans (clc hI) (by simp[Nat.card_Icc])
 calc _<=∑ _x∈ I,abT d:=sls hR
  _=(I.card:Y)*abT d:=by simp
  _<=_:=by gcongr
lemma tbe (hPc:PropPcoin) (hPM:PropPM) (M d:ℕ) (hM:3<=M) (hd1:112<=d):
 (∑ o:Qn d,(r d o)^2)-B d M<=2*(d:Y)*abT d+KC*320*(19/20:Y)^M:=by
 let T:=(univ:Finset (Qn d)).filter fun o=>o ∉ BoxFinset d M
 have hde:(∑ o:Qn d,(r d o)^2)-B d M=∑ o∈ T,(r d o)^2:=by
  unfold B;have h:=sum_filter_add_sum_filter_not (univ:Finset (Qn d)) (.∈ BoxFinset d M) fun o=>(r d o)^2
  rw[show univ.filter (.∈ BoxFinset d M)=BoxFinset d M by ext;simp] at h;linarith
 rw[hde]
 let adm (p:ℕ×ℕ):=(2*p.1+p.2+2)+(if 3<=p.2 then (p.2-1)/2 else 0)+p.1/2+2<=d
 let iA:=(Icc 0 d).filter fun E=>3*d<=8*E/\E<=d/2
 let iB:=(Icc 0 d).filter fun L' =>d/2< L'/\8*L'<=5*d
 let i1:=Ico M d×ˢ Ico 2 d;let i2:=Ico 0 d×ˢ Ico M d
 let iC:=(i1∪i2).filter adm
 let rA (E:ℕ):=(univ:Finset (Qn d)).filter fun o=>sL d o=E
 let rB (L':ℕ):=(univ:Finset (Qn d)).filter fun o=>sO d o=some L'
 let rC (p:ℕ×ℕ):=(univ:Finset (Qn d)).filter (InMajorArc d p.1 p.2)
 have hcv:∀ o∈ T,(r d o)^2<=(∑ E∈ iA,if o∈ rA E then (r d o)^2 else 0)+
  (∑ L'∈ iB,if o∈ rB L' then (r d o)^2 else 0)+(∑ p∈ iC,if o∈ rC p then (r d o)^2 else 0):=by
  intro o ho;have hnb:o ∉ BoxFinset d M:=(mF.mp ho).2;have t1:0<=∑ E∈ iA,if o∈ rA E then (r d o)^2 else 0:=snn fun _ _=>by split_ifs <;> positivity
  have t2:0<=∑ L'∈ iB,if o∈ rB L' then (r d o)^2 else 0:=snn fun _ _=>by split_ifs <;> positivity
  have t3:0<=∑ p∈ iC,if o∈ rC p then (r d o)^2 else 0:=snn fun _ _=>by split_ifs <;> positivity
  have hs:=sS d o;have hLl:sL d o<=d/2:=hs.2.1;by_cases hA:3*d<=8*sL d o
  . linarith [sgl iA rA (sL d o) o (mF.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,hA,hLl⟩) (by simp[rA])]
  . push Not at hA
    have hBC:(∃ L',sO d o=some L'/\d/2< L'/\8*L'<=5*d)\/(adm (sL d o,sK d o)/\2<=sK d o/\sK d o< d):=by
     have h5:=hs.2.2.2.2
     cases ho:sO d o with
    |none=>right;simp[adm,show sK d o=2 by simp[sK,ho]];omega
    |some L' =>
      rw[ho] at h5;by_cases h5':8*L'<=5*d;exact Or.inl ⟨L',rfl,h5.2.1,h5'⟩
      right;simp[adm,show sK d o=max 2 (d-sL d o-L') by simp[sK,ho]]
      refine ⟨?_,by omega⟩
      split_ifs with h3
      . by_cases h2':d-sL d o-L'<=2;rw[max_eq_left h2'];omega;rw[max_eq_right (by omega)];omega
      . omega
    rcases hBC with ⟨L',ho,h1,h2⟩|⟨ha',hK2,hKd⟩
    . linarith [sgl iB rB L' o (mF.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,h1,h2⟩) (by simp[rB,ho])]
    . have ha:=sI d o
      have hor:M<=sL d o\/M<=sK d o:=by by_contra hl;push Not at hl;exact hnb (mbx hl.1 hK2 hl.2 ha)
      have hx:(sL d o,sK d o)∈ iC:=mF.mpr ⟨by
       rcases hor with hL|hK
       . exact mem_union_left _ (mP.mpr ⟨mC.mpr ⟨hL,by omega⟩,mC.mpr ⟨hK2,hKd⟩⟩)
       . exact mem_union_right _ (mP.mpr ⟨mC.mpr ⟨Nat.zero_le _,by omega⟩,mC.mpr ⟨hK,hKd⟩⟩),ha'⟩
      linarith [sgl iC rC (sL d o,sK d o) o hx (by simp[rC,ha])]
 have hs1:(∑ o∈ T,(r d o)^2)<=(∑ E∈ iA,∑ o∈ rA E,(r d o)^2)+(∑ L'∈ iB,∑ o∈ rB L',(r d o)^2)+(∑ p∈ iC,∑ o∈ rC p,(r d o)^2):=by have hc:=sls hcv;simp[sum_add_distrib] at hc;linarith [slf T iA rA,slf T iB rB,slf T iC rC]
 have hAb:=abS iA rA (fun E hL=>by obtain ⟨_,h1,h2⟩:=mF.mp hL;exact mem_Icc.mpr ⟨(by omega:1<=E),(by omega:E<=d)⟩) fun E hL=>by
  obtain ⟨_,h1,h2⟩:=mF.mp hL
  refine cl2' hPc (Ls:=E) (rA E) (by omega) (max_le (by omega) (by omega)) ?_ E h1 (by omega);intro o ho D h0 hd;have hl:sL d o=E:=(mF.mp ho).2;have hs:=sS d o;have h5:=hs.2.2.2.2
  cases ho:sO d o with
 |none=>rw[ho] at h5;exact ai (L':=d) hl hs.2.2.2.1 (by omega) le_rfl (Or.inl h5) h0 (by omega)
 |some L'=>rw[ho] at h5;exact ai hl hs.2.2.2.1 (by omega) h5.2.2.1 (Or.inr h5.2.2.2.2) h0 (by omega)
 have hBb:=abS iB rB (fun L' hL=>by obtain ⟨_,h1,h2⟩:=mF.mp hL;exact mem_Icc.mpr ⟨(by omega:1<=L'),(by omega:L'<=d)⟩) fun L' hL=>by
  obtain ⟨_,h1,h2⟩:=mF.mp hL
  refine cl2' hPc (Ls:=L') (rB L') (by omega) (max_le (by omega) (by omega)) ?_ (d-L') (by omega) (by omega);intro o ho D h0 hd;have ho:sO d o=some L':=(mF.mp ho).2;have hs:=sS d o;have h5:=hs.2.2.2.2;rw[ho] at h5;exact aii hs.1 rfl hs.2.2.2.1 h5.1 h5.2.2.1 ⟨h5.2.2.2.1,h5.2.2.2.2⟩ h0 hd
 have hCb:(∑ p∈ iC,∑ o∈ rC p,(r d o)^2)<=KC*320*(19/20:Y)^M:=by
  let wf (p:ℕ×ℕ):Y:=KC*(19/20)^p.1*(7/8)^p.2
  have h1:=spg M d 2 d (19/20) (7/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num);have h2:=spg 0 d M d (19/20) (7/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num);have hu:=sum_union_inter (s₁:=i1) (s₂:=i2) (f:=wf)
  have hi:0<=∑ p∈ i1∩i2,wf p:=snn fun _ _=>by dsimp[wf];positivity
  have h1':KC*((19/20:Y)^M/(1-19/20))*((7/8:Y)^2/(1-7/8))<=KC*160*(19/20)^M:=by
   rw[show (19/20:Y)^M/(1-19/20)=20*(19/20)^M by ring]
   nlinarith [show (7/8:Y)^2/(1-7/8)<=8 by norm_num,show (0:Y)<=KC*(19/20)^M by positivity]
  have h2':KC*((19/20:Y)^0/(1-19/20))*((7/8:Y)^M/(1-7/8))<=KC*160*(19/20)^M:=by
   have hp:(7/8:Y)^M<=(19/20:Y)^M:=pll (by norm_num) (by norm_num) M
   have:=mlm hp (show (0:Y)<=KC*160 by dsimp[KC];norm_num)
   rw[show KC*((19/20:Y)^0/(1-19/20))*((7/8:Y)^M/(1-7/8))=KC*160*(7/8)^M by norm_num;ring];linarith
  calc _<=∑ p∈ iC,wf p:=sls fun p hp=>by
        obtain ⟨hu',ha'⟩:=mF.mp hp;have hK2:2<=p.2:=by
         rcases mem_union.mp hu' with x|y
         . exact (mC.mp (mP.mp x).2).1
         . exact le_trans (by omega:2<=M) (mC.mp (mP.mp y).2).1
        exact ml2' hPM hK2 ha'
   _<=∑ p∈ i1∪i2,wf p:=sum_le_sum_of_subset_of_nonneg (fss _ _) fun _ _ _=>by dsimp[wf];positivity
   _<=(∑ p∈ i1,wf p)+(∑ p∈ i2,wf p):=by linarith
   _<=KC*160*(19/20)^M+KC*160*(19/20)^M:=add_le_add (le_trans h1 h1') (le_trans h2 h2')
   _=_:=by ring
 linarith
end Sec1
theorem sec1_ratio_eq_sum_r_sq (n : ℕ) :
    (a n : ℝ) / ((2 : ℝ) ^ n * (Nat.fib (n + 1) : ℝ) ^ 2) =
      ∑ θ : Fin n → ZMod 2, (r n θ) ^ 2 :=
  Sec1.rq n
theorem sec1_halfA_tail (hPcoin : PropPcoin) (hPM : PropPM) : HalfATailProp := by
 open Filter Metric Real in
 intro ε hε M₀
 have hM:Tendsto (fun M:ℕ=>Sec1.KC*320*(19/20:ℝ)^M) atTop (nhds 0):=by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:ℝ)<=19/20) (by norm_num:(19/20:ℝ)< 1)).const_mul (Sec1.KC*320)
 obtain ⟨M1,hM1⟩:=Metric.tendsto_atTop.mp hM (ε/2) (by linarith)
 let M:=max (max M₀ 3) M1
 have hMb:Sec1.KC*320*(19/20:ℝ)^M< ε/2:=by
  have:=hM1 M (le_max_right _ _);rw[dist_eq,sub_zero,abs_of_nonneg (by positivity)] at this;exact this
 have hd:Tendsto (fun d:ℕ=>2678*(d:ℝ)^3*(97/100:ℝ)^d) atTop (nhds 0):=by
  rw[show (fun d:ℕ=>2678*(d:ℝ)^3*(97/100:ℝ)^d)=(fun d:ℕ=>2678*((d:ℝ)^3/(100/97:ℝ)^d)) from by
   ext d;rw[show (97/100:ℝ)^d=((100/97:ℝ)^d)⁻¹ by rw[<- inv_pow];norm_num];ring]
  simpa using (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num:(1:ℝ)< 100/97)).const_mul (2678:ℝ)
 obtain ⟨N1,hN1⟩:=Metric.tendsto_atTop.mp hd (ε/2) (by linarith)
 refine ⟨M,le_trans (max_le_max_left M₀ (by norm_num:1<=3)) (le_max_left _ _),max 112 N1,fun d hd=>?_⟩
 have hx:=Sec1.tbe hPcoin hPM M d (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hd)
 have hp:2*(d:ℝ)*Sec1.abT d<=2678*(d:ℝ)^3*(97/100:ℝ)^d:=by
  have h1:2*(d:ℝ)*((8*d+5:ℕ):ℝ)*103<=2678*(d:ℝ)^3:=by
   have dr:(1:ℝ)<=(d:ℝ):=by exact_mod_cast (by have:=le_trans (le_max_left 112 N1) hd;omega:1<=d)
   push_cast;nlinarith [sq_nonneg (d:ℝ)]
  have:=mul_le_mul_of_nonneg_right h1 (show (0:ℝ)<=(97/100:ℝ)^d by positivity)
  unfold Sec1.abT;linarith
 have hl:2678*(d:ℝ)^3*(97/100:ℝ)^d< ε/2:=by
  have:=hN1 d (le_trans (le_max_right _ _) hd);rw[dist_eq,sub_zero,abs_of_nonneg (by positivity)] at this;exact this
 linarith
theorem sec1_main_of_halfA_halfB
    (hHalfA : HalfATailProp)
    (hHalfB_pt : ∀ M, Filter.Tendsto (fun n => B n M) Filter.atTop (nhds (L M)))
    (hHalfB_sum : Filter.Tendsto L Filter.atTop (nhds C₀)) :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((2 : ℝ) ^ n * (Nat.fib (n + 1) : ℝ) ^ 2))
      Filter.atTop (nhds C₀) := by
 open Finset Metric Real in
 rw[funext sec1_ratio_eq_sum_r_sq,Metric.tendsto_atTop];intro ε hε
 obtain ⟨M₀,hM₀⟩:=Metric.tendsto_atTop.mp hHalfB_sum (ε/3) (by linarith)
 obtain ⟨M,hMM₀,N₁,hN₁⟩:=hHalfA (ε/3) (by linarith) M₀
 obtain ⟨N₂,hN₂⟩:=Metric.tendsto_atTop.mp (hHalfB_pt M) (ε/3) (by linarith)
 refine ⟨max N₁ N₂,fun n hn=>?_⟩
 have hBl:B n M<=∑ θ:Fin n -> ZMod 2,(r n θ)^2:=sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _=>sq_nonneg _
 have h1:|(∑ θ:Fin n -> ZMod 2,(r n θ)^2)-B n M|< ε/3:=by rw[abs_of_nonneg (sub_nonneg.mpr hBl)];exact hN₁ n (le_trans (le_max_left _ _) hn)
 have h2:|B n M-L M|< ε/3:=by simpa [dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn)
 have h3:|L M-C₀|< ε/3:=by simpa [dist_eq] using hM₀ M (le_trans (le_max_left M₀ 1) hMM₀)
 rw[dist_eq]
 have t1:=abs_add_le (((∑ θ:Fin n -> ZMod 2,(r n θ)^2)-B n M)+(B n M-L M)) (L M-C₀)
 have t2:=abs_add_le ((∑ θ:Fin n -> ZMod 2,(r n θ)^2)-B n M) (B n M-L M)
 rw[show ((∑ θ:Fin n -> ZMod 2,(r n θ)^2)-B n M)+(B n M-L M)+(L M-C₀)=(∑ θ:Fin n -> ZMod 2,(r n θ)^2)-C₀ by ring] at t1
 linarith
namespace Sec2
open Finset Real
open Nat (fib fib_add fib_add_two fib_mono fib_pos)
open List (mem_cons_of_mem map_append sum_append append_assoc cons_append)
open Matrix (mul_apply transpose transpose_mul det_mul det_fin_two)
abbrev P:=(ZMod 2)[X]
abbrev Ls:=List P
abbrev Iq:=IsSeq
noncomputable abbrev A:=aux
noncomputable abbrev pt:=polyOfTheta
abbrev sm:=smallMod
abbrev dL (p:P) (n:ℕ):=p=0 \/ p.natDegree<=n
abbrev dT (p:P) (n:ℕ):=p=0 \/ p.natDegree< n
noncomputable abbrev uF (d:ℕ) (t:Fin d -> ZMod 2) (m b:P):=pt d t*m+b*X^d
noncomputable abbrev smP (d sg:ℕ) (p q:(Fin d -> ZMod 2) × Ls):=
 sm d (sg+1) (pt d p.1*(A p.2).1+pt d q.1*(A q.2).1) /\
 sm d (sg+1) (pt d p.1*(A p.2).2+pt d q.1*(A q.2).2)
lemma zC (c:ZMod 2):c=0 \/ c=1:=by fin_cases c;exact .inl rfl;exact .inr rfl
lemma z0 (x:ZMod 2):x+x=0:=by rcases zC x with rfl|rfl <;> decide
lemma p0 (p:P):p+p=0:=CharTwo.add_self_eq_zero p
lemma pE {p q:P} (h:p+q=0):p=q:=CharTwo.add_eq_zero.mp h
lemma pCn (x y z:P):(x+z)+(y+z)=x+y:=by rw[show (x+z)+(y+z)=(x+y)+(z+z) by ring,p0,add_zero]
lemma eDt (x y:P) (C D:P×P):(x*C.1+y*D.1)*D.2+(x*C.2+y*D.2)*D.1=x*pdet C D:=by
 rw[show (x*C.1+y*D.1)*D.2+(x*C.2+y*D.2)*D.1=x*pdet C D+(y*D.1*D.2+y*D.1*D.2) by unfold pdet;ring,p0,add_zero]
lemma cDv {m x b c:P} (hc:IsCoprime b c) (h1:m∣x*b) (h2:m∣x*c):m∣x:=by
 rcases hc with ⟨u,v,h⟩;rw[show x=u*(x*b)+v*(x*c) by linear_combination -x*h];exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
lemma pM {p:P} (hp:p≠0):p.Monic:=(zC p.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hp)
lemma dA {x y:P} {b:ℕ} (hx:dT x b) (hy:dT y b):dT (x+y) b:=by
 rcases hx with rfl|hx <;> rcases hy with rfl|hy
 exact .inl (by simp);exact .inr (by simpa using hy);exact .inr (by simpa using hx)
 exact .inr (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hx hy))
lemma dM {x y:P} {a b:ℕ} (hx:dT x a) (hy:dL y b):dT (x*y) (a+b):=by
 rcases hx with rfl|hx;exact .inl (by simp);rcases hy with rfl|hy;exact .inl (by simp)
 exact .inr (lt_of_le_of_lt natDegree_mul_le (by omega))
lemma dLM {x y:P} {a b:ℕ} (hx:dL x a) (hy:dL y b):dL (x*y) (a+b):=by
 rcases hx with rfl|hx;exact .inl (by simp);rcases hy with rfl|hy;exact .inl (by simp)
 exact .inr (le_trans natDegree_mul_le (by omega))
lemma mL1 (q:P):q∈letters1 ↔ q.natDegree=1:=by
 constructor
 intro h;simp[letters1] at h;rcases h with rfl|rfl <;> compute_degree!
 intro h
 have hz:q≠0:=fun z=>by rw[z,natDegree_zero] at h;omega
 have h1:q.coeff 1=1:=by simpa[h] using (pM hz).coeff_natDegree
 have he:q=X+C (q.coeff 0):=by
  ext k;match k with
 |0=>rw[coeff_add,coeff_X_zero,coeff_C_zero,zero_add]
 |1=>rw[coeff_add,coeff_X_one,coeff_C_of_ne_zero one_ne_zero,add_zero,h1]
 |k+2=>rw[coeff_eq_zero_of_natDegree_lt (by omega),coeff_add,coeff_X_of_ne_one (by omega),coeff_C_of_ne_zero (by omega),add_zero]
 rcases zC (q.coeff 0) with z|z <;> (rw[he,z];simp[letters1])
lemma mL2 (q:P):q∈letters2 ↔ q.natDegree=2:=by
 constructor
 intro h;simp[letters2] at h;rcases h with rfl|rfl|rfl|rfl <;> compute_degree!
 intro h
 have hz:q≠0:=fun z=>by rw[z,natDegree_zero] at h;omega
 have h2:q.coeff 2=1:=by simpa[h] using (pM hz).coeff_natDegree
 have he:q=X^2+C (q.coeff 1)*X+C (q.coeff 0):=by
  ext k;match k with
 |0=>rw[coeff_add,coeff_add,coeff_X_pow,if_neg (by omega),coeff_C_mul,coeff_X_zero,mul_zero,coeff_C_zero,add_zero,zero_add]
 |1=>rw[coeff_add,coeff_add,coeff_X_pow,if_neg (by omega),coeff_C_mul,coeff_X_one,mul_one,coeff_C_of_ne_zero one_ne_zero,add_zero,zero_add]
 |2=>rw[coeff_add,coeff_add,coeff_X_pow,if_pos rfl,coeff_C_mul,coeff_X_of_ne_one (by omega),mul_zero,coeff_C_of_ne_zero (by omega),add_zero,add_zero,h2]
 |k+3=>rw[coeff_eq_zero_of_natDegree_lt (by omega)];simp[coeff_X_pow]
 rcases zC (q.coeff 1) with a|a <;> rcases zC (q.coeff 0) with b|b <;> (rw[he,a,b];simp[letters2])
lemma cL1:letters1.card=2:=by simp[letters1,show (X:P)≠X+1 from fun z=>by have:=congrArg (coeff · 0) z;simp at this]
lemma cL2:letters2.card=4:=by
 have nc:∀ (p q:P) k, p.coeff k≠q.coeff k -> p≠q:=fun _ _ k c h=>c (congrArg (fun r=>r.coeff k) h)
 simp[letters2,nc (X^2) (X^2+1) 0 (by simp[coeff_X_pow]),nc (X^2) (X^2+X) 1 (by simp[coeff_X_pow]),nc (X^2) (X^2+X+1) 0 (by simp[coeff_X_pow]),
  nc (X^2+1) (X^2+X) 0 (by simp[coeff_X_pow]),nc (X^2+1) (X^2+X+1) 1 (by simp[coeff_X_pow]),nc (X^2+X) (X^2+X+1) 0 (by simp[coeff_X_pow])]
lemma mCF {A:Finset P} {B:Finset Ls} {l:Ls}:l∈consFinset A B ↔ ∃ q∈A, ∃ t∈B, l=q::t:=by
 simp[consFinset];exact ⟨fun ⟨q,t,h,e⟩=>⟨q,h.1,t,h.2,e.symm⟩,fun ⟨q,hq,t,ht,e⟩=>⟨q,t,⟨hq,ht⟩,e.symm⟩⟩
lemma cCF (A:Finset P) (B:Finset Ls):(consFinset A B).card=A.card*B.card:=by
 rw[consFinset,card_image_of_injOn (fun _ _ _ _ h=>by simp at h;exact Prod.ext h.1 h.2),card_product]
lemma i0:Iq 0 []:=⟨by simp,by simp⟩
lemma qS {n:ℕ} {q:P} {t:Ls} (h:Iq n (q::t)):q.natDegree+(t.map fun r=>r.natDegree).sum=n:=by simpa using h.2
lemma iCs {n:ℕ} {q:P} {t:Ls} (hq:q.natDegree=1\/q.natDegree=2) (ht:Iq n t):Iq (q.natDegree+n) (q::t):=
 ⟨fun r hr=>(List.mem_cons.mp hr).elim (·▸hq) (ht.1 r),by simp[ht.2]⟩
lemma iTl {n:ℕ} {q:P} {t:Ls} (h:Iq n (q::t)):Iq (n-q.natDegree) t:=⟨fun r hr=>h.1 r (mem_cons_of_mem q hr),Nat.eq_sub_of_add_eq' (qS h)⟩
lemma iRv {n:ℕ} {l:Ls} (h:Iq n l):Iq n l.reverse:=⟨fun q hq=>h.1 q (List.mem_reverse.mp hq),by rw[List.map_reverse,List.sum_reverse,h.2]⟩
lemma iAp {n1 n2:ℕ} {x y:Ls} (hx:Iq n1 x) (hy:Iq n2 y):Iq (n1+n2) (x++y):=
 ⟨fun q hq=>(List.mem_append.mp hq).elim (hx.1 q) (hy.1 q),by rw[map_append,sum_append,hx.2,hy.2]⟩
lemma iN {l:Ls} (h:Iq 0 l):l=[]:=by
 cases l with|nil=>rfl|cons q t=>have:=qS h;have:=h.1 q (by simp);omega
lemma mW (n:ℕ) (l:Ls):l∈W n ↔ Iq n l:=by
 induction n using Nat.strong_induction_on generalizing l with|h n ih=>match n with
|0=>simp[W];exact ⟨fun h=>h▸i0,iN⟩
|1=>
  simp[W,mCF,mL1];constructor
  rintro ⟨q,hq,rfl⟩;exact ⟨by simp[hq],by simp[hq]⟩
  intro h;cases l with
 |nil=>have:=h.2;simp at this
 |cons q t=>
   have hq:q.natDegree=1:=by have hs:=qS h;rcases h.1 q (by simp) with e|e;exact e;have:=iTl h;omega
   exact ⟨q,hq,by simp[iN (by simpa[hq] using iTl h)]⟩
|n+2=>
  simp[W,mCF,mL1,mL2];constructor
  rintro (⟨q,hq,t,ht,rfl⟩|⟨q,hq,t,ht,rfl⟩)
  simpa[hq,show 1+(n+1)=n+2 by omega] using iCs (Or.inl hq) ((ih (n+1) (by omega) t).mp ht)
  simpa[hq,show 2+n=n+2 by omega] using iCs (Or.inr hq) ((ih n (by omega) t).mp ht)
  intro h;cases l with
 |nil=>have:=h.2;simp at this
 |cons q t=>
   rcases h.1 q (by simp) with e|e
   · exact .inl ⟨q,e,t,(ih (n+1) (by omega) t).mpr (by simpa[e] using iTl h),rfl⟩
   · exact .inr ⟨q,e,t,(ih n (by omega) t).mpr (by simpa[e] using iTl h),rfl⟩
lemma cW (n:ℕ):(W n).card=F n:=by
 unfold F;induction n using Nat.strong_induction_on with|h n ih=>match n with
|0=>simp[W]|1=>simp[W,cCF,cL1]
|n+2=>
  rw[W,card_union_of_disjoint]
  rw[cCF,cCF,cL1,cL2,ih (n+1) (by omega),ih n (by omega),show n+2+1=n+3 by omega,show n+1+1=n+2 by omega,
   @fib_add_two (n+1),@fib_add_two n,show 2^(n+2)=4*2^n by ring,show 2^(n+1)=2*2^n by ring];ring
  rw[disjoint_left];intro _ h1 h2;rw[mCF] at h1 h2
  rcases h1 with ⟨q1,hq1,_,_,rfl⟩;rcases h2 with ⟨q2,hq2,_,_,he⟩
  have e:=(List.cons.inj he).1;rw[mL1] at hq1;rw[mL2] at hq2;rw[e] at hq1;omega
lemma Fp (n:ℕ):0< F n:=Nat.mul_pos (by positivity) (fib_pos.mpr (Nat.succ_pos n))
lemma Fm {x y:ℕ} (h:x<=y):F x<=F y:=Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h) (fib_mono (Nat.succ_le_succ h))
lemma Fml (x y:ℕ):F x*F y<=F (x+y):=by
 unfold F;have hf:fib (x+1)*fib (y+1)<=fib (x+y+1):=by have:=fib_add x y;omega
 calc 2^x*fib (x+1)*(2^y*fib (y+1))=2^(x+y)*(fib (x+1)*fib (y+1)):=by rw[pow_add];ring
  _ <= 2^(x+y)*fib (x+y+1):=Nat.mul_le_mul_left _ hf
lemma F4 {k:ℕ} (hk:1<=k):4*F (k-1)<=2*F k:=by
 obtain ⟨m,rfl⟩:∃ m,k=m+1:=⟨k-1,by omega⟩;unfold F;simp only[Nat.add_sub_cancel]
 calc 4*(2^m*fib (m+1))=2*(2^(m+1)*fib (m+1)):=by rw[pow_succ];ring
  _ <= 2*(2^(m+1)*fib (m+1+1)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fib_mono (by omega)))
lemma F12 {k:ℕ} (hk:2<=k):F k<=3*(4*F (k-2)):=by
 obtain ⟨m,rfl⟩:∃ m,k=m+2:=⟨k-2,by omega⟩;unfold F;simp only[Nat.add_sub_cancel]
 have hf:fib (m+2+1)<=3*fib (m+1):=by
  have h1:fib (m+3)=fib (m+1)+fib (m+2):=fib_add_two
  have h2:fib (m+2)<=2*fib (m+1):=by
   cases m with|zero=>decide|succ r=>
    have hf:fib (r+3)=fib (r+1)+fib (r+2):=fib_add_two
    have hm:fib (r+1)<=fib (r+2):=fib_mono (by omega)
    change fib (r+3)<=2*fib (r+2);omega
  change fib (m+3)<=3*fib (m+1);omega
 calc 2^(m+2)*fib (m+2+1)<=2^(m+2)*(3*fib (m+1)):=Nat.mul_le_mul_left _ hf
  _ = 3*(4*(2^m*fib (m+1))):=by rw[pow_add];ring
lemma chM (x y:ZMod 2):chi (x+y)=chi x*chi y:=by rcases zC x with rfl|rfl <;> rcases zC y with rfl|rfl <;> simp[chi,z0]
lemma sCI {n:ℕ} (v:Fin n->ZMod 2):(∑ t:Fin n->ZMod 2, chi (∑ i:Fin n, t i*v i))=if v=0 then (2:ℝ)^n else 0:=by
 by_cases hv:v=0;subst hv;simp[chi]
 simp[hv];obtain ⟨i0,hi0⟩:∃ i0, v i0≠0:=by by_contra h;push Not at h;exact hv (funext h)
 have hi1:v i0=1:=(zC (v i0)).resolve_left hi0
 let f:(Fin n->ZMod 2)->(Fin n->ZMod 2):=fun t=>Function.update t i0 (t i0+1)
 let e:(Fin n->ZMod 2)≃(Fin n->ZMod 2):=(show Function.Involutive f from fun t=>by ext j;by_cases h:j=i0;subst h;simp[f,add_assoc,z0];simp[f,h]).toPerm
 have hn:(∑ t:Fin n->ZMod 2, chi (∑ i, t i*v i))=-(∑ t:Fin n->ZMod 2, chi (∑ i, t i*v i)):=
  calc _ = ∑ t, chi (∑ i, e t i*v i):=(Equiv.sum_comp e _).symm
   _ = ∑ t, -chi (∑ i, t i*v i):=sum_congr rfl fun t _=>by
    have hs:(∑ i, e t i*v i)=(∑ i, t i*v i)+1:=by
     have hd:=(sum_sub_distrib (s:=univ) (f:=fun i=>e t i*v i) (g:=fun i=>t i*v i)).symm
     have h1:(∑ i, (e t i*v i-t i*v i))=1:=by
      rw[sum_eq_single i0];change f t i0*v i0-t i0*v i0=1;simp[f,hi1]
      intro j _ hj;change f t j*v j-t j*v j=0;simp[f,hj];intro h;exact absurd (mem_univ i0) h
     linear_combination hd+h1
    rw[hs,chM];simp[chi]
   _ = _:=sum_neg_distrib _
 linarith
lemma cpT {n k:ℕ} (t:Fin n->ZMod 2):(pt n t).coeff k=if h:k< n then t ⟨n-1-k,by omega⟩ else 0:=by
 rw[show pt n t=∑ i:Fin n, C (t i)*X^(n-1-i.val) from rfl,finsetSum_coeff]
 by_cases hk:k< n
 simp[hk];rw[sum_eq_single ⟨n-1-k,by omega⟩]
 rw[if_pos (by dsimp only;omega)]
 intro i _ hn;rw[if_neg (fun z=>hn (Fin.ext (by dsimp only;omega)))]
 intro h;exact absurd (mem_univ _) h
 simp[hk];exact sum_eq_zero fun i _=>by rw[if_neg (by omega)]
lemma ptInj (n:ℕ):Function.Injective (pt n):=fun t1 t2 h=>funext fun i=>by
 have hc:=congrArg (fun p:P=>p.coeff (n-1-i.val)) h;rw[cpT,cpT,dif_pos (by omega),dif_pos (by omega)] at hc
 rwa [show (⟨n-1-(n-1-i.val),by omega⟩:Fin n)=i from Fin.ext (by dsimp only;omega)] at hc
lemma ptDeg {n:ℕ} (t:Fin n->ZMod 2):dT (pt n t) n:=by
 by_cases h0:pt n t=0;exact .inl h0;right;by_contra hg;push Not at hg
 exact leadingCoeff_ne_zero.mpr h0 (by change (pt n t).coeff _=0;rw[cpT,dif_neg (by omega)])
lemma mPLt {k:ℕ} {p:P}:p∈polysLt k ↔ dT p k:=by
 constructor
 intro h;rcases mem_image.mp h with ⟨t,_,rfl⟩;exact ptDeg t
 intro h;refine mem_image.mpr ⟨thetaOfPoly k p,mem_univ _,?_⟩;ext m;rw[cpT];by_cases hm:m< k
 simp[hm,thetaOfPoly];congr 1;omega
 simp[hm];rcases h with rfl|hd;simp;exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
lemma pairEq {d:ℕ} (hd:1<=d) (t:Fin d->ZMod 2) (p:P):pair d t p=(pt d t*p).coeff (d-1):=by
 rw[show pair d t p=∑ i:Fin d, t i*p.coeff i.val from rfl,show pt d t=∑ i:Fin d, C (t i)*X^(d-1-i.val) from rfl,sum_mul,finsetSum_coeff]
 refine sum_congr rfl fun i _=>?_;rw[mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos (by omega)];congr 2;omega
lemma sCP {s d:ℕ} (hsd:s+1<=d) (p:P):(∑ b∈polysLt (s+1), chi ((p*b).coeff (d-1)))=if sm d (s+1) p then (2:ℝ)^(s+1) else 0:=by
 unfold polysLt;rw[sum_image (fun _ _ _ _ h=>ptInj (s+1) h)]
 have he:(∑ v:Fin (s+1)->ZMod 2, chi ((p*pt (s+1) v).coeff (d-1)))=∑ v:Fin (s+1)->ZMod 2, chi (∑ i:Fin (s+1), v i*p.coeff (d-1-(s-i.val))):=
  sum_congr rfl fun v _=>congrArg chi <| by
   rw[show pt (s+1) v=∑ i:Fin (s+1), C (v i)*X^(s+1-1-i.val) from rfl,mul_sum,finsetSum_coeff]
   refine sum_congr rfl fun i _=>?_
   rw[show s+1-1-i.val=s-i.val by omega,show p*(C (v i)*X^(s-i.val))=C (v i)*(X^(s-i.val)*p) by ring,coeff_C_mul,coeff_X_pow_mul',if_pos (by omega)]
 rw[he,sCI]
 have hi:(fun i:Fin (s+1)=>p.coeff (d-1-(s-i.val)))=0 ↔ sm d (s+1) p:=
  ⟨fun h0 k h1 h2=>by simpa[show d-1-(s-(k-(d-(s+1))))=k by omega] using congrFun h0 ⟨k-(d-(s+1)),by omega⟩,
   fun hs=>funext fun i=>hs (d-1-(s-i.val)) (by omega) (by omega)⟩
 by_cases h:sm d (s+1) p;rw[if_pos (hi.mpr h),if_pos h];rw[if_neg (mt hi.mp h),if_neg h]
lemma sCB {s d:ℕ} (hsd:s+1<=d) (p1 p2:P):
 (∑ b∈polysLt (s+1)×ˢpolysLt (s+1), chi ((p1*b.1+p2*b.2).coeff (d-1)))=if sm d (s+1) p1/\sm d (s+1) p2 then (4:ℝ)^(s+1) else 0:=by
 rw[sum_product,show (∑ b1∈polysLt (s+1), ∑ b2∈polysLt (s+1), chi ((p1*b1+p2*b2).coeff (d-1)))=
  (∑ b1∈polysLt (s+1), chi ((p1*b1).coeff (d-1)))*(∑ b2∈polysLt (s+1), chi ((p2*b2).coeff (d-1))) from by
  rw[sum_mul_sum];exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by rw[coeff_add,chM],sCP hsd,sCP hsd]
 by_cases h1:sm d (s+1) p1 <;> by_cases h2:sm d (s+1) p2
 simp[h1,h2,←mul_pow];norm_num;simp[h1,h2];simp[h1,h2];simp[h1,h2]
lemma smA {d m:ℕ} {p q:P} (hp:sm d m p) (hq:sm d m q):sm d m (p+q):=fun k h1 h2=>by simp[hp k h1 h2,hq k h1 h2]
lemma smMn {d m1 m2:ℕ} {p:P} (hm:m1<=m2) (hp:sm d m2 p):sm d m1 p:=fun k h1 h2=>hp k (by omega) h2
lemma smMl {d m N:ℕ} {p q:P} (hp:sm d m p) (hq:q.natDegree<=N):sm d (m-N) (p*q):=by
 intro k h1 h2;rw[coeff_mul];refine sum_eq_zero fun x hx=>?_
 have:x.1+x.2=k:=by simpa[Finset.mem_antidiagonal] using hx
 by_cases hj:x.2<=N;rw[hp x.1 (by omega) (by omega),zero_mul]
 rw[coeff_eq_zero_of_natDegree_lt (by omega:q.natDegree< x.2),mul_zero]
lemma smMd {d m:ℕ} {p:P} (hp:sm d m p):dT (p%ₘX^d) (d-m):=by
 by_cases hr:p%ₘX^d=0;exact .inl hr;right;by_contra hg;push Not at hg
 have hl:(p%ₘX^d).natDegree< d:=by
  by_cases hd0:d=0;subst hd0;exact absurd (by simp[modByMonic_one]:p%ₘ(X^0:P)=0) hr
  have:=natDegree_modByMonic_lt p (monic_X_pow (R:=ZMod 2) d) fun h1=>hd0 (by simpa[natDegree_X_pow] using congrArg natDegree h1)
  simpa[natDegree_X_pow] using this
 have hc:(p%ₘX^d).coeff (p%ₘX^d).natDegree=p.coeff (p%ₘX^d).natDegree:=by
  have h1:=congrArg (fun q:P=>q.coeff (p%ₘX^d).natDegree) (modByMonic_add_div p (X^d))
  rw[coeff_add,coeff_X_pow_mul',if_neg (by omega),add_zero] at h1;exact h1
 exact leadingCoeff_ne_zero.mpr hr (hc.trans (hp _ hg hl))
lemma axP (n:ℕ) {l:Ls} (hl:Iq n l):
 (A l).1.Monic/\(A l).1.natDegree=n/\(l=[]/\(A l).2=0\/(A l).2.Monic/\(A l).2.natDegree< n)/\IsCoprime (A l).1 (A l).2:=by
 induction l generalizing n with
|nil=>have:=hl.2.symm;subst this;exact ⟨monic_one,by simp[aux],Or.inl ⟨rfl,rfl⟩,isCoprime_one_left⟩
|cons q t ih=>
  have hs:=qS hl;obtain ⟨hpm,hpd,hqi,hc⟩:=ih _ (iTl hl)
  have hqp:1<=q.natDegree:=by rcases hl.1 q (by simp) with h|h <;> omega
  have hqm:q.Monic:=pM fun z=>by simp[z] at hqp
  have hm1:(q*(A t).1).Monic:=hqm.mul hpm
  have hd1:(q*(A t).1).natDegree=n:=by rw[hqm.natDegree_mul hpm,hpd];omega
  have hlt:(A t).2.degree<(q*(A t).1).degree:=by
   rcases hqi with ⟨_,z⟩|⟨hm2,h2⟩;simp[z,degree_eq_natDegree hm1.ne_zero]
   rw[degree_eq_natDegree hm2.ne_zero,degree_eq_natDegree hm1.ne_zero];exact_mod_cast (by omega:(A t).2.natDegree<(q*(A t).1).natDegree)
  refine ⟨hm1.add_of_left hlt,by dsimp only[A,aux];rw[natDegree_add_eq_left_of_degree_lt hlt,hd1],Or.inr ⟨hpm,by change (A t).1.natDegree< n;omega⟩,?_⟩
  rcases hc with ⟨u,v,h⟩;exact ⟨v,u-v*q,by dsimp only[A,aux];linear_combination h⟩
lemma axD {n:ℕ} {l:Ls} (h:Iq n l):dL (A l).1 n/\dL (A l).2 n:=
 let a:=axP n h;⟨Or.inr a.2.1.le,a.2.2.1.elim (fun x=>Or.inl x.2) (fun x=>Or.inr x.2.le)⟩
lemma axI {l1 l2:Ls} (h1:∀ q∈l1, q.natDegree=1\/q.natDegree=2) (h2:∀ q∈l2, q.natDegree=1\/q.natDegree=2) (he:A l1=A l2):l1=l2:=by
 induction l1 generalizing l2 with
|nil=>cases l2 with|nil=>rfl|cons q t=>exact absurd (congrArg Prod.snd he).symm (axP _ ⟨fun r hr=>h2 r (mem_cons_of_mem q hr),rfl⟩).1.ne_zero
|cons q1 t1 ih=>cases l2 with
 |nil=>exact absurd (congrArg Prod.snd he) (axP _ ⟨fun r hr=>h1 r (mem_cons_of_mem q1 hr),rfl⟩).1.ne_zero
 |cons q2 t2=>
   have hp:(A t1).1=(A t2).1:=congrArg Prod.snd he
   have hf:q1*(A t1).1+(A t1).2=q2*(A t2).1+(A t2).2:=congrArg Prod.fst he;rw[←hp] at hf
   have a1:=axP _ ⟨fun r hr=>h1 r (mem_cons_of_mem q1 hr),rfl⟩
   have a2:=axP _ ⟨fun r hr=>h2 r (mem_cons_of_mem q2 hr),rfl⟩
   have dl:∀ {l:Ls} {m:ℕ}, (A l).1.Monic -> (A l).1.natDegree=m -> (l=[]/\(A l).2=0\/(A l).2.Monic/\(A l).2.natDegree< m) -> (A l).2.degree<(A l).1.degree:=
    fun hm hd hi=>by
     rcases hi with ⟨_,z⟩|⟨hm2,hl⟩;simp[z,degree_eq_natDegree hm.ne_zero]
     rw[degree_eq_natDegree hm2.ne_zero,degree_eq_natDegree hm.ne_zero,hd];exact_mod_cast hl
   have hs:(q1-q2)*(A t1).1=(A t2).2-(A t1).2:=by linear_combination hf
   have hq:q1=q2:=by
    by_contra hn
    have lo:(A t1).1.degree<=((q1-q2)*(A t1).1).degree:=by rw[degree_mul,add_comm];simpa using add_le_add_right (zero_le_degree_iff.mpr (sub_ne_zero.mpr hn)) _
    exact not_lt_of_ge (hs▸lo) (lt_of_le_of_lt (degree_sub_le _ _) (max_lt (hp.symm▸dl a2.1 a2.2.1 a2.2.2.1) (dl a1.1 a1.2.1 a1.2.2.1)))
   rw[hq,ih (fun r hr=>h1 r (mem_cons_of_mem q1 hr)) (fun r hr=>h2 r (mem_cons_of_mem q2 hr)) (Prod.ext hp (by rw[hq,sub_self,zero_mul] at hs;exact (sub_eq_zero.mp hs.symm).symm))]
lemma eqD0 {n1 n2:ℕ} {l1 l2:Ls} (h1:Iq n1 l1) (h2:Iq n2 l2) (hd:pdet (A l1) (A l2)=0):l1=l2:=by
 have a1:=axP n1 h1;have a2:=axP n2 h2;have he:(A l1).1*(A l2).2=(A l2).1*(A l1).2:=by simpa[mul_comm] using pE hd
 have hf:(A l1).1=(A l2).1:=eq_of_monic_of_associated a1.1 a2.1
  (associated_of_dvd_dvd (a1.2.2.2.dvd_of_dvd_mul_right ⟨(A l2).2,he.symm⟩) (a2.2.2.2.dvd_of_dvd_mul_right ⟨(A l1).2,he⟩))
 exact axI h1.1 h2.1 (Prod.ext hf (mul_left_cancel₀ a2.1.ne_zero (hf▸he)).symm)
lemma dDg {n1 n2:ℕ} {l1 l2:Ls} (h1:Iq n1 l1) (h2:Iq n2 l2) (hp:pdet (A l1) (A l2)≠0):(pdet (A l1) (A l2)).natDegree< n1+n2:=by
 have a1:=axP n1 h1;have a2:=axP n2 h2
 have t1:=dM (a:=n2) (b:=n1) (a2.2.2.1.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.2)) (Or.inr a1.2.1.le)
 have t2:=dM (a:=n1) (b:=n2) (a1.2.2.1.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.2)) (Or.inr a2.2.1.le)
 rw[mul_comm (A l2).2] at t1;rw[add_comm n2 n1] at t1;exact (dA t1 t2).resolve_left hp
lemma apI {n:ℕ} {x1 x2 y1 y2:Ls} (h1:Iq n x1) (h2:Iq n x2) (he:x1++y1=x2++y2):x1=x2/\y1=y2:=by
 induction x1 generalizing n x2 with
|nil=>have:=iN (h1.2.symm▸h2);subst this;exact ⟨rfl,he⟩
|cons q1 t1 ih=>cases x2 with|nil=>exact absurd (iN (h2.2.symm▸h1)) (by simp)|cons q2 t2=>
  rcases List.cons.inj he with ⟨rfl,hr⟩;obtain ⟨ht,hy⟩:=ih (iTl h1) (iTl h2) hr;exact ⟨by rw[ht],hy⟩
noncomputable def mL (q:P):Matrix (Fin 2) (Fin 2) P:=!![q,1;1,0]
noncomputable def mWrd:Ls -> Matrix (Fin 2) (Fin 2) P|[]=>1|q::l=>mL q*mWrd l
lemma mwA (x y:Ls):mWrd (x++y)=mWrd x*mWrd y:=by induction x with|nil=>simp[mWrd]|cons _ _ ih=>simp[mWrd,ih,Matrix.mul_assoc]
lemma mwT (w:Ls):transpose (mWrd w)=mWrd w.reverse:=by
 induction w with|nil=>simp[mWrd]|cons q _ ih=>
  have h:transpose (mL q)=mL q:=by ext i j;fin_cases i <;> fin_cases j <;> simp[mL]
  simp[mWrd,transpose_mul,ih,h,mwA]
lemma axC (w:Ls):A w=(mWrd w 0 0,mWrd w 1 0):=by induction w with|nil=>simp[A,aux,mWrd]|cons _ _ ih=>simp[A,aux,mWrd,ih,mul_apply,Fin.sum_univ_two,mL]
lemma cAp (x y:Ls):cont (x++y)=(A x.reverse).1*(A y).1+(A x.reverse).2*(A y).2:=by
 have hb:A x.reverse=(mWrd x 0 0,mWrd x 0 1):=by rw[axC,←mwT];rfl
 rw[cont,show aux (x++y)=A (x++y) from rfl,axC,mwA,hb,axC y];simp[mul_apply,Fin.sum_univ_two]
lemma detM (w:Ls):(mWrd w).det=1:=by
 induction w with|nil=>simp[mWrd]|cons _ _ ih=>rw[mWrd,det_mul,ih,mul_one,det_fin_two];simpa[mL] using CharTwo.neg_eq (1:P)
lemma dAx {m a1 a2:P} {x y1 y2:Ls}
 (h0:m∣a1*(A (x++y1)).1+a2*(A (x++y2)).1) (h1:m∣a1*(A (x++y1)).2+a2*(A (x++y2)).2):
 (m∣a1*(A y1).1+a2*(A y2).1)/\(m∣a1*(A y1).2+a2*(A y2).2):=by
 set M:=mWrd x;have hd:M 0 0*M 1 1+M 0 1*M 1 0=1:=by have:=detM x;rwa [det_fin_two,sub_eq_add_neg,CharTwo.neg_eq] at this
 have ha:∀ y, A (x++y)=(M 0 0*(A y).1+M 0 1*(A y).2,M 1 0*(A y).1+M 1 1*(A y).2):=fun y=>by rw[axC,mwA,axC y];simp[M,mul_apply,Fin.sum_univ_two]
 rw[ha y1,ha y2] at h0 h1;set u:=a1*(A y1).1+a2*(A y2).1;set v:=a1*(A y1).2+a2*(A y2).2
 have dv:∀ c d:P, m∣c*(M 0 0*u+M 0 1*v)+d*(M 1 0*u+M 1 1*v):=fun c d=>by
  rw[show M 0 0*u+M 0 1*v=a1*(M 0 0*(A y1).1+M 0 1*(A y1).2)+a2*(M 0 0*(A y2).1+M 0 1*(A y2).2) by simp[u,v];ring,
   show M 1 0*u+M 1 1*v=a1*(M 1 0*(A y1).1+M 1 1*(A y1).2)+a2*(M 1 0*(A y2).1+M 1 1*(A y2).2) by simp[u,v];ring]
  exact dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _)
 exact ⟨by simpa[show M 1 1*(M 0 0*u+M 0 1*v)+M 0 1*(M 1 0*u+M 1 1*v)=(M 0 0*M 1 1+M 0 1*M 1 0)*u+(M 1 1*M 0 1*v+M 1 1*M 0 1*v) by ring,hd,p0] using dv (M 1 1) (M 0 1),
  by simpa[show M 1 0*(M 0 0*u+M 0 1*v)+M 0 0*(M 1 0*u+M 1 1*v)=(M 0 0*M 1 1+M 0 1*M 1 0)*v+(M 1 0*M 0 0*u+M 1 0*M 0 0*u) by ring,hd,p0] using dv (M 1 0) (M 0 0)⟩
noncomputable def Ys (d s:ℕ) (i:Fin 2):Finset Ls:=if i.val=0 then W (d-s) else consFinset letters2 (W (d-s-1))
lemma ySq {d s:ℕ} (h1:1<=s) (hd:s<=d-1) (i:Fin 2) {Y:Ls} (hY:Y∈Ys d s i):Iq (d-s+i.val) Y:=by
 fin_cases i;simp[Ys] at hY;simpa using (mW (d-s) Y).mp hY
 simp[Ys,mCF,mL2] at hY;rcases hY with ⟨q,hq,t,ht,rfl⟩
 simpa[hq,show 2+(d-s-1)=d-s+1 by omega] using iCs (Or.inr hq) ((mW (d-s-1) t).mp ht)
lemma yCd {d s:ℕ} (h1:1<=s) (hd:s<=d-1) (i:Fin 2):F (d-s+i.val)<=3*(Ys d s i).card:=by
 fin_cases i;simp only[Ys,↓reduceIte,add_zero,cW];omega
 simp[Ys,cCF,cL2,cW];simpa[show d-s+1-2=d-s-1 by omega] using F12 (k:=d-s+1) (by omega)
lemma spEx {d s:ℕ} {w:Ls} (hw:Iq d w) (hsd:s<=d):
 (∃ x y, Iq s x/\Iq (d-s) y/\w=x++y)\/(1<=s/\s+1<=d/\∃ x q t, Iq (s-1) x/\q.natDegree=2/\Iq (d-s-1) t/\w=x++(q::t)):=by
 induction w generalizing d s with
|nil=>
  have h0:d=0:=by simpa using hw.2.symm
  subst h0
  have:s=0:=by omega
  subst this;exact .inl ⟨[],[],i0,i0,rfl⟩
|cons q r ih=>
  have hr:=iTl hw;by_cases hs0:s=0;subst hs0;exact .inl ⟨[],q::r,i0,by simpa using hw,rfl⟩
  have hsum:=qS hw;rcases hw.1 q (by simp) with hq|hq
  rcases ih hr (s:=s-1) (by omega) with ⟨x,y,hx,hy,he⟩|⟨_,_,x,q2,t,hx,hq2,ht,he⟩
  exact .inl ⟨q::x,y,by simpa[hq,show 1+(s-1)=s by omega] using iCs (Or.inl hq) hx,by simpa[hq,show d-1-(s-1)=d-s by omega] using hy,by simp[he]⟩
  exact .inr ⟨by omega,by omega,q::x,q2,t,by simpa[hq,show 1+(s-1-1)=s-1 by omega] using iCs (Or.inl hq) hx,hq2,by simpa[hq,show d-1-(s-1)-1=d-s-1 by omega] using ht,by simp[he]⟩
  by_cases hs1:s=1;subst hs1;exact .inr ⟨le_rfl,by omega,[],q,r,i0,hq,by simpa[hq,show d-1-1=d-2 by omega] using hr,rfl⟩
  rcases ih hr (s:=s-2) (by omega) with ⟨x,y,hx,hy,he⟩|⟨_,_,x,q2,t,hx,hq2,ht,he⟩
  exact .inl ⟨q::x,y,by simpa[hq,show 2+(s-2)=s by omega] using iCs (Or.inr hq) hx,by simpa[hq,show d-2-(s-2)=d-s by omega] using hy,by simp[he]⟩
  exact .inr ⟨by omega,by omega,q::x,q2,t,by simpa[hq,show 2+(s-2-1)=s-1 by omega] using iCs (Or.inr hq) hx,hq2,by simpa[hq,show d-2-(s-2)-1=d-s-1 by omega] using ht,by simp[he]⟩
lemma apPr {n1 n2:ℕ} {u1 u2 v1 v2:Ls} (h1:Iq n1 u1) (h2:Iq n2 u2) (hle:n1<=n2) (h:u1++v1=u2++v2):∃ z, u2=u1++z:=by
 induction u1 generalizing n1 n2 u2 with|nil=>exact ⟨u2,rfl⟩|cons a u ih=>cases u2 with
|nil=>
  have:n2=0:=by simpa using h2.2.symm
  have:=qS h1;have:=h1.1 a (by simp);omega
|cons _ u2'=>rcases List.cons.inj h with ⟨rfl,h1'⟩;obtain ⟨z,hz⟩:=ih (iTl h1) (iTl h2) (by omega) h1';exact ⟨z,by simp[hz]⟩
lemma wSp {d s:ℕ} (h1:1<=s) (hd:s<=d-1):
 let P0:=(W s×ˢYs d s 0).image fun p=>p.1++p.2
 let P1:=(W (s-1)×ˢYs d s 1).image fun p=>p.1++p.2
 W d=P0∪P1/\Disjoint P0 P1/\
 (∀ p1∈W s×ˢYs d s 0, ∀ p2∈W s×ˢYs d s 0, p1.1++p1.2=p2.1++p2.2 -> p1=p2)/\
 (∀ p1∈W (s-1)×ˢYs d s 1, ∀ p2∈W (s-1)×ˢYs d s 1, p1.1++p1.2=p2.1++p2.2 -> p1=p2):=by
 intro P0 P1;refine ⟨?_,?_,?_,?_⟩
 ext w;constructor
 intro hw;rcases spEx ((mW d w).mp hw) (s:=s) (by omega) with ⟨x,y,hx,hy,rfl⟩|⟨_,_,x,q,t,hx,hq,ht,rfl⟩
 exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨(mW s x).mpr hx,by simp[Ys,mW];exact hy⟩,rfl⟩)
 exact mem_union_right _ (mem_image.mpr ⟨(x,q::t),mem_product.mpr ⟨(mW (s-1) x).mpr hx,by simp[Ys,mCF,mL2,mW];exact ⟨hq,ht⟩⟩,rfl⟩)
 intro hw;rw[mW];rcases mem_union.mp hw with h|h <;> (rcases mem_image.mp h with ⟨⟨x,y⟩,hxy,rfl⟩;rw[mem_product] at hxy)
 exact (show s+(d-s+0)=d by omega)▸iAp ((mW s x).mp hxy.1) (ySq h1 hd 0 hxy.2)
 exact (show (s-1)+(d-s+1)=d by omega)▸iAp ((mW (s-1) x).mp hxy.1) (ySq h1 hd 1 hxy.2)
 rw[disjoint_left];intro _ a0 a1
 rcases mem_image.mp a0 with ⟨⟨x0,y0⟩,m0,e0⟩;rcases mem_image.mp a1 with ⟨⟨x1,y1⟩,m1,e1⟩
 rw[mem_product] at m0 m1;have hx0:=(mW s x0).mp m0.1;have hx1:=(mW (s-1) x1).mp m1.1
 have hy1:=m1.2;simp[Ys,mCF,mL2] at hy1;rcases hy1 with ⟨q,hq,t,_,rfl⟩
 have hap:x1++(q::t)=x0++y0:=e1.trans e0.symm;obtain ⟨z,hz⟩:=apPr hx1 hx0 (by omega) hap;rw[hz,append_assoc] at hap
 have hzy:q::t=z++y0:=List.append_cancel_left hap;cases z with
|nil=>have:=hx0.2;rw[hz,List.append_nil,hx1.2] at this;omega
|cons _ _=>have hs:=hx0.2;rw[hz,map_append,sum_append,hx1.2,List.map_cons,List.sum_cons,←(List.cons.inj hzy).1,hq] at hs;omega
 intro p1 a1 p2 a2 h;rw[mem_product] at a1 a2;have:=apI ((mW s p1.1).mp a1.1) ((mW s p2.1).mp a2.1) h;exact Prod.ext this.1 this.2
 intro p1 a1 p2 a2 h;rw[mem_product] at a1 a2;have:=apI ((mW (s-1) p1.1).mp a1.1) ((mW (s-1) p2.1).mp a2.1) h;exact Prod.ext this.1 this.2
lemma fSp {d s:ℕ} (h1:1<=s) (hd:s<=d-1):F d=F s*(Ys d s 0).card+F (s-1)*(Ys d s 1).card:=by
 obtain ⟨hW,hdj,a0,a1⟩:=wSp h1 hd
 rw[←cW d,hW,card_union_of_disjoint hdj,card_image_of_injOn a0,card_image_of_injOn a1,card_product,card_product,cW,cW]
lemma sSp {d s:ℕ} (h1:1<=s) (hd:s<=d-1) (t:Fin d->ZMod 2):
 S d t=∑ i:Fin 2, ∑ x∈W (s-i.val), ∑ Y∈Ys d s i, chi (pair d t ((A x.reverse).1*(A Y).1+(A x.reverse).2*(A Y).2)):=by
 obtain ⟨hW,hdj,a0,a1⟩:=wSp h1 hd;rw[Fin.sum_univ_two];unfold S
 rw[hW,sum_union hdj,sum_image a0,sum_image a1,sum_product,sum_product]
 congr 1 <;> exact sum_congr rfl fun (_:Ls) _=>sum_congr rfl fun _ _=>by rw[cAp]
lemma lBoi {α:Type*} {s d:ℕ} (hsd:s+1<=d) (J:Finset α) (v:α->P×P) (g:α->ℝ) (hg:∀ j∈J, |g j|<=1):
 (∑ x∈W s, ∑ j∈J, g j*chi (((v j).1*(A x.reverse).1+(v j).2*(A x.reverse).2).coeff (d-1)))^2<=
 (F s:ℝ)*(4:ℝ)^(s+1)*(((J×ˢJ).filter fun p=>sm d (s+1) ((v p.1).1+(v p.2).1)/\sm d (s+1) ((v p.1).2+(v p.2).2)).card:ℝ):=by
 let B:=polysLt (s+1)×ˢpolysLt (s+1)
 let φ:α->P×P->ℝ:=fun j b=>chi (((v j).1*b.1+(v j).2*b.2).coeff (d-1))
 let G:P×P->ℝ:=fun b=>(∑ j∈J, g j*φ j b)^2
 let pr:α->α->Prop:=fun a c=>sm d (s+1) ((v a).1+(v c).1)/\sm d (s+1) ((v a).2+(v c).2)
 have hcs:=sq_sum_le_card_mul_sum_sq (s:=W s) (f:=fun x=>∑ j∈J, g j*φ j (A x.reverse));rw[cW] at hcs
 have hs:(∑ x∈W s, G (A x.reverse))<=∑ b∈B, G b:=by
  have hi:Set.InjOn (fun x:Ls=>A x.reverse) (W s:Set _):=fun x1 h1 x2 h2 h=>List.reverse_injective (axI (iRv ((mW s x1).mp h1)).1 (iRv ((mW s x2).mp h2)).1 h)
  have hm:(W s).image (fun x=>A x.reverse)⊆B:=fun _ hb=>by
   rcases mem_image.mp hb with ⟨x,hx,rfl⟩;have a:=axP s (iRv ((mW s x).mp hx))
   rw[mem_product,mPLt,mPLt];exact ⟨Or.inr (by omega),a.2.2.1.elim (fun h=>Or.inl h.2) (fun h=>Or.inr (by omega))⟩
  rw[←sum_image hi];exact sum_le_sum_of_subset_of_nonneg hm fun _ _ _=>sq_nonneg _
 let χ:=fun a c (b:P×P)=>chi ((((v a).1+(v c).1)*b.1+((v a).2+(v c).2)*b.2).coeff (d-1))
 have he:(∑ b∈B, G b)=∑ a∈J, ∑ c∈J, (g a*g c)*∑ b∈B, χ a c b:=by
  have e0:(∑ b∈B, G b)=∑ b∈B, ∑ a∈J, ∑ c∈J, (g a*g c)*χ a c b:=
   sum_congr rfl fun b _=>by
    dsimp only[G,φ];rw[sq,sum_mul_sum];exact sum_congr rfl fun a _=>sum_congr rfl fun c _=>by
     have hc:φ a b*φ c b=χ a c b:=by dsimp only[φ,χ];rw[←chM,←coeff_add];congr 2;ring
     linear_combination (g a*g c)*hc
  rw[e0,sum_comm];exact sum_congr rfl fun _ _=>by rw[sum_comm];exact sum_congr rfl fun _ _=>(mul_sum _ _ _).symm
 have hb:(∑ a∈J, ∑ c∈J, (g a*g c)*∑ b∈B, χ a c b)<=∑ a∈J, ∑ c∈J, if pr a c then (4:ℝ)^(s+1) else 0:=
  sum_le_sum fun a h1=>sum_le_sum fun c h2=>by
   rw[sCB hsd];have hp:g a*g c<=1:=le_trans (le_abs_self _) (by rw[abs_mul];nlinarith [hg a h1,hg c h2,abs_nonneg (g a),abs_nonneg (g c)])
   have hn:0<=(if pr a c then (4:ℝ)^(s+1) else 0):=by split_ifs <;> positivity
   nlinarith
 have hq:(∑ a∈J, ∑ c∈J, if pr a c then (4:ℝ)^(s+1) else 0)=(4:ℝ)^(s+1)*(((J×ˢJ).filter fun p=>pr p.1 p.2).card:ℝ):=by
  rw[←sum_product (s:=J) (t:=J) (fun p:α×α=>if pr p.1 p.2 then (4:ℝ)^(s+1) else 0),sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_comm]
 exact hcs.trans (by rw[mul_assoc];exact mul_le_mul_of_nonneg_left (hs.trans (he.le.trans (hb.trans hq.le))) (Nat.cast_nonneg _))
noncomputable def Qc (d s:ℕ) (Z:Finset (Fin d->ZMod 2)) (i:Fin 2):ℕ:=((Z×ˢYs d s i)×ˢ(Z×ˢYs d s i) |>.filter fun p=>smP d (s-i.val) p.1 p.2).card
lemma bIq {d s:ℕ} (h1:1<=s) (hd:s<=d-1) (Z:Finset (Fin d->ZMod 2)):
 (∑ t∈Z, |S d t|)<=∑ i:Fin 2, (2:ℝ)^(s-i.val+1)*√((F (s-i.val):ℝ)*(Qc d s Z i:ℝ)):=by
 let g:(Fin d->ZMod 2)->ℝ:=fun t=>if 0<=S d t then 1 else -1
 have hga:∀ t, |g t|<=1:=fun t=>by dsimp[g];split_ifs <;> norm_num
 have hgm:∀ t, g t*S d t=|S d t|:=fun t=>by dsimp[g];split_ifs with h;rw[one_mul,abs_of_nonneg h];rw[neg_one_mul,abs_of_neg (lt_of_not_ge h)]
 let G:=fun t (x Y:Ls)=>g t*chi (pair d t ((A x.reverse).1*(A Y).1+(A x.reverse).2*(A Y).2))
 have hs:(∑ t∈Z, |S d t|)=∑ i:Fin 2, ∑ x∈W (s-i.val), ∑ p∈Z×ˢYs d s i, g p.1*chi (((pt d p.1*(A p.2).1)*(A x.reverse).1+(pt d p.1*(A p.2).2)*(A x.reverse).2).coeff (d-1)):=
  calc _ = ∑ t∈Z, g t*S d t:=sum_congr rfl fun t _=>(hgm t).symm
   _ = ∑ t∈Z, ∑ i:Fin 2, ∑ x∈W (s-i.val), ∑ Y∈Ys d s i, G t x Y:=sum_congr rfl fun t _=>by rw[sSp h1 hd t,mul_sum];exact sum_congr rfl fun _ _=>by rw[mul_sum];exact sum_congr rfl fun _ _=>mul_sum _ _ _
   _ = ∑ i:Fin 2, ∑ x∈W (s-i.val), ∑ t∈Z, ∑ Y∈Ys d s i, G t x Y:=by rw[sum_comm];exact sum_congr rfl fun _ _=>sum_comm
   _ = _:=sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by rw[sum_product];exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by dsimp only[G];rw[pairEq (by omega)];congr 3;ring
 rw[hs];refine sum_le_sum fun i _=>?_
 have hsq:=lBoi (by omega:s-i.val+1<=d) (Z×ˢYs d s i) (fun p=>(pt d p.1*(A p.2).1,pt d p.1*(A p.2).2)) (fun p=>g p.1) (fun p _=>hga p.1)
 have hn:0<=(2:ℝ)^(s-i.val+1)*√((F (s-i.val):ℝ)*(Qc d s Z i:ℝ)):=by positivity
 have hr:(F (s-i.val):ℝ)*(4:ℝ)^(s-i.val+1)*(Qc d s Z i:ℝ)=((2:ℝ)^(s-i.val+1)*√((F (s-i.val):ℝ)*(Qc d s Z i:ℝ)))^2:=by rw[mul_pow,sq_sqrt (by positivity),←pow_mul,mul_comm _ 2,pow_mul];norm_num;ring
 exact (le_abs_self _).trans (by rw[←sqrt_sq_eq_abs,←sqrt_sq hn];exact sqrt_le_sqrt (hr▸hsq))
lemma cnA {d s N:ℕ} {f f2:P} {C D:P×P} (h1:sm d (s+1) (f*C.1+f2*D.1)) (h2:sm d (s+1) (f*C.2+f2*D.2)) (d1:D.1.natDegree<=N) (d2:D.2.natDegree<=N):sm d (s+1-N) (f*pdet C D):=by
 rw[←eDt f f2 C D];exact smA (smMl h1 d2) (smMl h2 d1)
lemma cnB {d s N:ℕ} {f f2:P} {C:P×P} (hs:N<=s) (hsm:s+N=d) (hm:C.1.Monic) (hd1:C.1.natDegree=N) (hd2:C.2=0\/C.2.natDegree< N) (hc:IsCoprime C.1 C.2)
 (hf:dT f d) (hf2:dT f2 d) (h1:sm d (s+1) (f*C.1+f2*C.1)) (h2:sm d (s+1) (f*C.2+f2*C.2)):f=f2:=by
 set g:=f+f2;set q1:=g*C.1/ₘX^d;set r1:=g*C.1%ₘX^d;set q2:=g*C.2/ₘX^d;set r2:=g*C.2%ₘX^d
 have dv1:r1+X^d*q1=g*C.1:=modByMonic_add_div _ (X^d);have dv2:r2+X^d*q2=g*C.2:=modByMonic_add_div _ (X^d)
 have hcr:X^d*(q1*C.2+q2*C.1)=r1*C.2+r2*C.1:=pE (by rw[show X^d*(q1*C.2+q2*C.1)+(r1*C.2+r2*C.1)=(r1+X^d*q1)*C.2+(r2+X^d*q2)*C.1 by ring,dv1,dv2,show g*C.2*C.1=g*C.1*C.2 by ring,p0])
 have hr1:dT r1 (d-(s+1)):=smMd (by simpa[g,add_mul] using h1:sm d (s+1) (g*C.1));have hr2:dT r2 (d-(s+1)):=smMd (by simpa[g,add_mul] using h2:sm d (s+1) (g*C.2))
 by_cases hd0:d=0;subst hd0;rw[hf.resolve_right (by omega),hf2.resolve_right (by omega)]
 have r0:r1*C.2+r2*C.1=0:=by
  by_contra hn;have hl:=(dA (dM hr1 (hd2.imp id Nat.le_of_lt)) (dM hr2 (Or.inr hd1.le))).resolve_left hn
  have hq:q1*C.2+q2*C.1≠0:=fun z=>hn (by rw[←hcr,z,mul_zero]);rw[←hcr,natDegree_mul (monic_X_pow d).ne_zero hq,natDegree_X_pow] at hl;omega
 have l0:q1*C.2+q2*C.1=0:=(mul_eq_zero.mp (r0▸hcr)).resolve_left (monic_X_pow d).ne_zero
 have r10:r1=0:=by have dv:=hc.dvd_of_dvd_mul_right ⟨r2,by rw[pE r0];ring⟩;by_contra hn;have:=natDegree_le_of_dvd dv hn;have:=hr1.resolve_left hn;omega
 have q10:q1=0:=by
  have dv:=hc.dvd_of_dvd_mul_right ⟨q2,by rw[pE l0];ring⟩;by_contra hn;have:=natDegree_le_of_dvd dv hn
  have hg0:g≠0:=left_ne_zero_of_mul fun z=>hn (by dsimp only[q1];rw[z];simp)
  have hgl:g.natDegree< d:=(dA hf hf2).resolve_left hg0
  have de:=congrArg natDegree (by rwa [r10,zero_add] at dv1:X^d*q1=g*C.1)
  rw[natDegree_mul (monic_X_pow d).ne_zero hn,natDegree_X_pow,natDegree_mul hg0 hm.ne_zero,hd1] at de;omega
 exact pE ((mul_eq_zero.mp (by rw[←dv1,r10,q10,mul_zero,zero_add])).resolve_right hm.ne_zero)
lemma lPrf {N:ℕ} {Y Y2:Ls} (hY:Iq N Y) (hY2:Iq N Y2) (hn:Y≠Y2):
 ∃ j, j<=N/\(∃ Q U V:Ls, Y=Q++U/\Y2=Q++V/\Iq j Q)/\2*(N-j)<=(pdet (A Y) (A Y2)).natDegree+4:=by
 induction Y generalizing N Y2 with
|nil=>
  have h0:N=0:=by simpa using hY.2.symm
  subst h0;exact absurd (iN hY2).symm hn
|cons q t ih=>cases Y2 with
|nil=>
  have h0:N=0:=by simpa using hY2.2.symm
  subst h0;exact absurd (iN hY) (by simp)
|cons q2 t2=>
  by_cases hqq:q=q2;subst hqq;obtain ⟨jc,hjc,⟨Q,U,V,hU,hV,hQ⟩,hd⟩:=ih (iTl hY) (iTl hY2) (fun h=>hn (by rw[h]))
  have ep:pdet (A (q::t)) (A (q::t2))=pdet (A t) (A t2):=by
   change pdet (q*(A t).1+(A t).2,(A t).1) (q*(A t2).1+(A t2).2,(A t2).1)=pdet (A t) (A t2)
   unfold pdet;rw[show (q*(A t).1+(A t).2)*(A t2).1+(A t).1*(q*(A t2).1+(A t2).2)=(q*(A t).1*(A t2).1+q*(A t).1*(A t2).1)+((A t).1*(A t2).2+(A t).2*(A t2).1) by ring,p0,zero_add]
  have hs:=qS hY
  refine ⟨q.natDegree+jc,by omega,⟨q::Q,U,V,by simp[hU],by simp[hV],iCs (hY.1 q (by simp)) hQ⟩,?_⟩
  rw[ep,show N-(q.natDegree+jc)=N-q.natDegree-jc by omega];exact hd
  refine ⟨0,by omega,⟨[],q::t,q2::t2,rfl,rfl,i0⟩,?_⟩;rw[Nat.sub_zero]
  have hq:=hY.1 q (by simp);have hq2:=hY2.1 q2 (by simp)
  have a1:=axP (N-q.natDegree) (iTl hY);have a2:=axP (N-q2.natDegree) (iTl hY2)
  have hqn:q+q2≠0:=fun z=>hqq (pE z);have ln:(q+q2)*(A t).1*(A t2).1≠0:=mul_ne_zero (mul_ne_zero hqn a1.1.ne_zero) a2.1.ne_zero
  have ld:((q+q2)*(A t).1*(A t2).1).natDegree=(q+q2).natDegree+(N-q.natDegree)+(N-q2.natDegree):=by rw[natDegree_mul (mul_ne_zero hqn a1.1.ne_zero) a2.1.ne_zero,natDegree_mul hqn a1.1.ne_zero,a1.2.1,a2.2.1]
  have ll:∀ {x:P}, dT x ((N-q.natDegree)+(N-q2.natDegree)) -> x.degree<((q+q2)*(A t).1*(A t2).1).degree:=fun {x} hx=>by
   rw[degree_eq_natDegree ln,ld];rcases hx with rfl|hx;simp;by_cases z:x=0;simp[z];rw[degree_eq_natDegree z];exact_mod_cast (by omega:x.natDegree<_)
  have u1:=dM (a:=N-q.natDegree) (b:=N-q2.natDegree) (a1.2.2.1.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.2)) (Or.inr a2.2.1.le)
  have u2:=dM (a:=N-q2.natDegree) (b:=N-q.natDegree) (a2.2.2.1.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.2)) (Or.inr a1.2.1.le)
  rw[mul_comm (A t2).2] at u2;rw[add_comm (N-q2.natDegree)] at u2
  rw[show pdet (A (q::t)) (A (q2::t2))=(q+q2)*(A t).1*(A t2).1+((A t).2*(A t2).1+(A t).1*(A t2).2) by simp[pdet,aux];ring,
   natDegree_add_eq_left_of_degree_lt (lt_of_le_of_lt (degree_add_le _ _) (max_lt (ll u1) (ll u2))),ld]
  have s1:=qS hY;have s2:=qS hY2
  rcases hq with e1|e1 <;> rcases hq2 with e2|e2 <;> omega
noncomputable def tD:ℕ->Ls->Ls×Ls|_,[]=>([],[])|0,w=>([],w)|k+1,q::t=>let r:=tD (k+1-q.natDegree) t; (q::r.1,r.2)
lemma tdP {j N:ℕ} {w:Ls} (hw:Iq N w) (hj:j<=N):w=(tD j w).1++(tD j w).2/\∃ dp, j<=dp/\dp<=j+1/\(j=0->dp=0)/\Iq dp (tD j w).1/\Iq (N-dp) (tD j w).2:=by
 induction w generalizing j N with
|nil=>
  have hN:N=0:=by simpa using hw.2.symm
  subst hN
  have h0:j=0:=by omega
  subst h0;change []=[]++[]/\∃ dp,0<=dp/\dp<=1/\(0=0->dp=0)/\Iq dp []/\Iq (0-dp) []
  exact ⟨rfl,0,le_rfl,by omega,fun _=>rfl,i0,i0⟩
|cons q t ih=>cases j with
 |zero=>change q::t=[]++(q::t)/\∃ dp,0<=dp/\dp<=1/\(0=0->dp=0)/\Iq dp []/\Iq (N-dp) (q::t);exact ⟨rfl,0,le_rfl,by omega,fun _=>rfl,i0,by simpa using hw⟩
 |succ k=>
   have hs:=qS hw;have hq:=hw.1 q (by simp)
   obtain ⟨ha,d2,h1,h2,h0,hp2,hr⟩:=ih (iTl hw) (j:=k+1-q.natDegree) (by omega)
   change q::t=(q::(tD (k+1-q.natDegree) t).1)++(tD (k+1-q.natDegree) t).2/\∃ dp,k+1<=dp/\dp<=k+2/\(k+1=0->dp=0)/\Iq dp (q::(tD (k+1-q.natDegree) t).1)/\Iq (N-dp) (tD (k+1-q.natDegree) t).2
   have hu:q.natDegree+d2<=k+2:=by by_cases z:k+1-q.natDegree=0;have:=h0 z;rcases hq with e|e <;> omega;rcases hq with e|e <;> omega
   exact ⟨by rw[cons_append,←ha],q.natDegree+d2,by omega,hu,fun h=>by omega,iCs hq hp2,by rwa [show N-(q.natDegree+d2)=N-q.natDegree-d2 by omega]⟩
lemma tdA {j jc:ℕ} {Q U:Ls} (hQ:Iq jc Q) (hj:j<=jc):(tD j (Q++U)).1=(tD j Q).1:=by
 induction Q generalizing j jc with
|nil=>
  have h0:jc=0:=by simpa using hQ.2.symm
  subst h0
  have:j=0:=by omega
  subst this;cases U <;> rfl
|cons q t ih=>cases j with|zero=>rfl|succ k=>
  have hs:=qS hQ;change q::(tD (k+1-q.natDegree) (t++U)).1=q::(tD (k+1-q.natDegree) t).1;rw[ih (iTl hQ) (by omega)]
noncomputable def tDL:ℕ->Ls->Ls×Ls|_,[]=>([],[])|k,q::t=>if q.natDegree<=k then let r:=tDL (k-q.natDegree) t; (q::r.1,r.2) else ([],q::t)
lemma tdLP {k e:ℕ} {w:Ls} (hw:Iq e w) (hke:k< e):
 w=(tDL k w).1++(tDL k w).2/\∃ dy, dy<=k/\Iq dy (tDL k w).1/\Iq (e-dy) (tDL k w).2/\(k=0/\dy=0\/1<=k/\(dy=k\/dy=k-1/\∃ q t,(tDL k w).2=q::t/\q.natDegree=2)):=by
 induction w generalizing k e with
|nil=>
  have h0:e=0:=by simpa using hw.2.symm
  omega
|cons q r ih=>
  have hs:=qS hw;have hq:=hw.1 q (by simp)
  rw[show tDL k (q::r)=if q.natDegree<=k then (q::(tDL (k-q.natDegree) r).1,(tDL (k-q.natDegree) r).2) else ([],q::r) from rfl]
  by_cases hqk:q.natDegree<=k
  rw[if_pos hqk];obtain ⟨ha,dy2,hl,hy2,hz2,hc⟩:=ih (iTl hw) (k:=k-q.natDegree) (by omega)
  refine ⟨by rw[cons_append,←ha],q.natDegree+dy2,by omega,iCs hq hy2,by rwa [show e-(q.natDegree+dy2)=e-q.natDegree-dy2 by omega],?_⟩
  rcases hc with ⟨k0,d0⟩|⟨_,de|⟨dm,q2,t2,hr2,hq2⟩⟩;rcases hq with e|e <;> omega;exact .inr ⟨by omega,Or.inl (by omega)⟩;exact .inr ⟨by omega,Or.inr ⟨by omega,q2,t2,hr2,hq2⟩⟩
  rw[if_neg hqk];refine ⟨rfl,0,by omega,i0,by simpa using hw,?_⟩
  by_cases k0:k=0;exact .inl ⟨k0,rfl⟩;exact .inr ⟨by omega,Or.inr ⟨by omega,q,r,rfl,by omega⟩⟩
noncomputable def ZC (e t:ℕ):Finset Ls:=if t=0 then W e else W (e-t)∪(W (e-t-1)×ˢletters2).image fun p=>p.1++[p.2]
lemma cZC {e t M:ℕ} (ht:t+1<=e) (he:e<=M+t):(ZC e t).card<=3*F M:=by
 by_cases z:t=0;subst z;simp[ZC,cW];have:=Fm (by omega:e<=M);omega
 simp[ZC,z];have h1:=card_union_le (W (e-t)) ((W (e-t-1)×ˢletters2).image fun p=>p.1++[p.2])
 have h2:((W (e-t-1)×ˢletters2).image fun p=>p.1++[p.2]).card<=4*F (e-t-1):=le_trans card_image_le (by rw[card_product,cW,cL2,mul_comm])
 rw[cW] at h1;have:=F4 (k:=e-t) (by omega);have:=Fm (by omega:e-t<=M);omega
lemma unMj {d L k:ℕ} {t:Fin d->ZMod 2} (hk:2<=k) (h:InMajorArc d L k t):
 ∃ m b:P, m.Monic/\m.natDegree=L/\b%ₘm=b/\IsCoprime b m/\dL (uF d t m b) (L+k)/\(3<=k->uF d t m b≠0/\(uF d t m b).natDegree=L+k):=by
 obtain ⟨m,b,hm,hd,hmd,hc,hf⟩:=h
 refine ⟨m,b,hm,hd,hmd,hc,?_,fun h3=>by simpa[h3] using hf⟩
 by_cases h3:3<=k;simp[h3] at hf;exact .inr hf.2.le
 simp[h3] at hf;exact hf.imp id (fun x=>by dsimp only[uF,pt];omega)
lemma oneD {m b m2 b2:P} {C D:P×P} (hc:IsCoprime b m) (hcC:IsCoprime C.1 C.2) (h1:m*m2∣b*m2*C.1+b2*m*D.1) (h2:m*m2∣b*m2*C.2+b2*m*D.2):m∣m2:=
 hc.symm.dvd_of_dvd_mul_left <| cDv hcC (by simpa[add_assoc,p0,add_zero] using dvd_add (dvd_trans ⟨m2,rfl⟩ h1) (⟨b2*D.1,by ring⟩:m∣b2*m*D.1)) (by simpa[add_assoc,p0,add_zero] using dvd_add (dvd_trans ⟨m2,rfl⟩ h2) (⟨b2*D.2,by ring⟩:m∣b2*m*D.2))
lemma mSp {d L k s N:ℕ} {m b m2 b2 f f2:P} {C D:P×P} (hs:2*L+k+1<=s) (hsm:s+N=d) (hN:2<=N)
 (hm:m.Monic) (hdm:m.natDegree=L) (hc:IsCoprime b m) (hm2:m2.Monic) (hdm2:m2.natDegree=L) (hc2:IsCoprime b2 m2)
 (hu:dL (f*m+b*X^d) (L+k)) (hu2:dL (f2*m2+b2*X^d) (L+k)) (hC1:dL C.1 N) (hC2:dL C.2 N) (hD1:dL D.1 N) (hD2:dL D.2 N)
 (hcC:IsCoprime C.1 C.2) (hcD:IsCoprime D.1 D.2) (s1:sm d (s+1) (f*C.1+f2*D.1)) (s2:sm d (s+1) (f*C.2+f2*D.2)):
 m=m2/\(m∣b*C.1+b2*D.1)/\(m∣b*C.2+b2*D.2)/\dT ((f*m+b*X^d)*C.1+(f2*m2+b2*X^d)*D.1) (L+N-1)/\dT ((f*m+b*X^d)*C.2+(f2*m2+b2*X^d)*D.2) (L+N-1):=by
 set u:=f*m+b*X^d;set u2:=f2*m2+b2*X^d
 have st:∀ {c c2:P}, dL c N -> dL c2 N -> sm d (s+1) (f*c+f2*c2) -> (m*m2∣b*m2*c+b2*m*c2)/\∃ r:P, u*m2*c+u2*m*c2=r*(m*m2)/\dT r (N-1):=fun {c c2} hc1 hc2 hs1=>by
  set p:=f*c+f2*c2;set q:=p/ₘX^d;set r:=p%ₘX^d
  have hdv:r+X^d*q=p:=modByMonic_add_div p (X^d)
  have hr:dT r (N-1):=(smMd hs1).imp id fun h=>by change r.natDegree< d-(s+1) at h;omega
  have hi:X^d*(q*(m*m2)+(b*m2*c+b2*m*c2))=(u*m2*c+u2*m*c2)+r*(m*m2):=pE (by
   rw[show X^d*(q*(m*m2)+(b*m2*c+b2*m*c2))+((u*m2*c+u2*m*c2)+r*(m*m2))=(r+X^d*q)*(m*m2)+((u+b*X^d)*m2*c+(u2+b2*X^d)*m*c2) by ring,hdv,
    show u+b*X^d=f*m by simp[u,add_assoc,p0],show u2+b2*X^d=f2*m2 by simp[u2,add_assoc,p0]]
   simp[p];rw[show (f*c+f2*c2)*(m*m2)+(f*m*m2*c+f2*m2*m*c2)=(f*m*m2*c+f*m*m2*c)+(f2*m*m2*c2+f2*m*m2*c2) by ring,p0,p0,add_zero])
  have hw:∀ {x y z:P}, dL x (L+k) -> y.natDegree=L -> dL z N -> dT (x*y*z) d:=fun hx hy hz=>
   (dM (b:=N) (dM (a:=L+k+1) (b:=L) (hx.imp id fun h=>by omega) (Or.inr hy.le)) hz).imp id fun h=>by omega
  have hrm:dT (r*(m*m2)) d:=(dM hr (dLM (Or.inr hdm.le) (Or.inr hdm2.le))).imp id fun h=>by omega
  have l0:q*(m*m2)+(b*m2*c+b2*m*c2)=0:=by
   rcases dA (dA (hw hu hdm2 hc1) (hw hu2 hdm hc2)) hrm with z|hl
   exact (mul_eq_zero.mp (z▸hi)).resolve_left (monic_X_pow d).ne_zero
   by_contra hn;rw[←hi,natDegree_mul (monic_X_pow d).ne_zero hn,natDegree_X_pow] at hl;omega
  exact ⟨⟨q,by rw[←pE l0];ring⟩,r,pE (by rw[l0,mul_zero] at hi;exact hi.symm),hr⟩
 obtain ⟨d1,r1,er1,lr1⟩:=st hC1 hD1 s1;obtain ⟨d2,r2,er2,lr2⟩:=st hC2 hD2 s2
 have mm:m=m2:=eq_of_monic_of_associated hm hm2 (associated_of_dvd_dvd (oneD hc hcC d1 d2) (oneD hc2 hcD (by rw[mul_comm m2 m,add_comm];exact d1) (by rw[mul_comm m2 m,add_comm];exact d2)))
 subst mm
 have cd:∀ {x:P}, m*m∣m*x -> m∣x:=fun ⟨q,hq⟩=>⟨q,mul_left_cancel₀ hm.ne_zero (by linear_combination hq)⟩
 have rb:∀ {r:P}, dT r (N-1) -> dT (r*m) (L+N-1):=fun h=>(dM h (Or.inr hdm.le)).imp id fun h2=>by omega
 exact ⟨rfl,cd (by rw[show m*(b*C.1+b2*D.1)=b*m*C.1+b2*m*D.1 by ring];exact d1),cd (by rw[show m*(b*C.2+b2*D.2)=b*m*C.2+b2*m*D.2 by ring];exact d2),
  (mul_left_cancel₀ hm.ne_zero (by linear_combination er1):u*C.1+u2*D.1=r1*m)▸rb lr1,(mul_left_cancel₀ hm.ne_zero (by linear_combination er2):u*C.2+u2*D.2=r2*m)▸rb lr2⟩
lemma lMBd {d L k s:ℕ} {i:Fin 2} (hk:2<=k) (hs:s=2*L+k+2) (hc:s+(if 3<=k then (k-1)/2 else 0)+L/2+2<=d)
 (Z:Finset (Fin d->ZMod 2)) (hZ:∀ t∈Z, InMajorArc d L k t) (q0:(Fin d->ZMod 2)×Ls) (hq0:q0∈Z×ˢYs d s i):
 ((Z×ˢYs d s i).filter fun p=>smP d (s-i.val) p q0).card<=3*F (d-s+i.val-(if 3<=k then (k-1)/2 else 0)-L/2):=by
 set sg:=s-i.val;set N:=d-s+i.val;set j:=if 3<=k then (k-1)/2 else 0;set t:=L/2
 set Pt:=(Z×ˢYs d s i).filter fun p=>smP d sg p q0
 have hsg:2*L+k+1<=sg:=by omega
 have hsm:sg+N=d:=by omega
 have hN:j+t+2<=N:=by omega
 have hs1:1<=s:=by omega
 have hsd:s<=d-1:=by omega
 rw[mem_product] at hq0;have hY0:=ySq hs1 hsd i hq0.2;have a0:=axP N hY0;have D0:=axD hY0
 obtain ⟨m0,b0,hm0,hdm0,_,hcb0,hu0,_⟩:=unMj hk (hZ q0.1 hq0.1)
 let u0:=uF d q0.1 m0 b0
 have sp:∀ p∈Pt, ∃ b, let u:=uF d p.1 m0 b; b%ₘm0=b/\IsCoprime b m0/\dL u (L+k)/\(3<=k->u≠0/\u.natDegree=L+k)/\
   (m0∣b*(A p.2).1+b0*(A q0.2).1)/\(m0∣b*(A p.2).2+b0*(A q0.2).2)/\dT (u*(A p.2).1+u0*(A q0.2).1) (L+N-1)/\dT (u*(A p.2).2+u0*(A q0.2).2) (L+N-1):=fun p hp=>by
  rcases mem_filter.mp hp with ⟨pm,ps⟩;rw[mem_product] at pm
  have hY:=ySq hs1 hsd i pm.2;have ap:=axP N hY;have Dp:=axD hY;obtain ⟨m,b,hm,hdm,hmd,hcb,hu,h3⟩:=unMj hk (hZ p.1 pm.1)
  have r:=mSp hsg hsm (by omega) hm hdm hcb hm0 hdm0 hcb0 hu hu0 Dp.1 Dp.2 D0.1 D0.2 ap.2.2.2 a0.2.2.2 ps.1 ps.2
  have em:m=m0:=r.1;subst em;exact ⟨b,hmd,hcb,hu,h3,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩
 have hpr:∀ p∈Pt, (tD j p.2).1=(tD j q0.2).1:=fun p hp=>by
  have pm:=(mem_filter.mp hp).1;rw[mem_product] at pm;have hY:=ySq hs1 hsd i pm.2
  by_cases h3:3<=k;by_cases ey:p.2=q0.2;rw[ey]
  obtain ⟨b,_,_,_,hm3,_,_,uv1,uv2⟩:=sp p hp;have u3:=hm3 h3;have dn:pdet (A p.2) (A q0.2)≠0:=fun z=>ey (eqD0 hY hY0 z)
  have ul:(uF d p.1 m0 b*pdet (A p.2) (A q0.2)).natDegree< L+2*N-1:=by
   rw[←eDt _ u0 (A p.2) (A q0.2)];have:=(dA (dM uv1 D0.2) (dM uv2 D0.1)).resolve_left (by rw[eDt];exact mul_ne_zero u3.1 dn);omega
  rw[natDegree_mul u3.1 dn,u3.2] at ul;obtain ⟨jc,_,⟨Q,U,V,e1,e2,hQ⟩,hd⟩:=lPrf hY hY0 ey
  have hjc:j<=jc:=by simp[j,if_pos h3];omega
  rw[e1,e2,tdA hQ hjc,tdA hQ hjc]
  rw[show j=0 from if_neg h3];cases p.2 <;> cases q0.2 <;> rfl
 obtain ⟨_,dp,_,_,_,hpq,_⟩:=tdP hY0 (by omega:j<=N);set pw:=(tD j q0.2).1;set e:=N-dp
 let dsR:=(fun p:(Fin d->ZMod 2)×Ls=>tDL t (tD j p.2).2.reverse)
 let mz:=fun p=>(dsR p).2.reverse;let my:=fun p=>(dsR p).1.reverse
 have dS:∀ p∈Pt, ∃ dy, dy<=t/\p.2=(pw++mz p)++my p/\Iq dy (my p)/\Iq (e-dy) (dsR p).2/\(t=0/\dy=0\/1<=t/\(dy=t\/dy=t-1/\∃ q qr,(dsR p).2=q::qr/\q.natDegree=2)):=fun p hp=>by
  have pm:=(mem_filter.mp hp).1;rw[mem_product] at pm;obtain ⟨sp,d2,_,_,_,hq,hr⟩:=tdP (ySq hs1 hsd i pm.2) (by omega:j<=N)
  have ed:d2=dp:=by have:=hq.2;rw[hpr p hp,hpq.2] at this;exact this.symm
  obtain ⟨rv,dy,hl,hy,hz,hc2⟩:=tdLP (iRv (by simpa[e,ed] using hr)) (by omega:t< e)
  exact ⟨dy,hl,by rw[sp,hpr p hp,append_assoc];congr 1;simpa[mz,my,dsR] using congrArg List.reverse rv,iRv hy,hz,hc2⟩
 have hm:∀ p∈Pt, mz p∈ZC e t:=fun p hp=>by
  obtain ⟨dy,_,_,_,hz,hc2⟩:=dS p hp;rcases hc2 with ⟨t0,d0⟩|⟨_,deq|⟨deq,q,qr,hr2,hq2⟩⟩
  rw[ZC,if_pos t0,mW];exact iRv (by rwa [d0,Nat.sub_zero] at hz)
  rw[ZC,if_neg (by omega:t≠0)];exact mem_union_left _ ((mW _ _).mpr (iRv (by rwa [deq] at hz)))
  rw[ZC,if_neg (by omega:t≠0)];refine mem_union_right _ (mem_image.mpr ⟨(qr.reverse,q),?_,by dsimp only[mz];rw[hr2];simp⟩)
  rw[mem_product,mW,mL2];have hqr:=iTl (hr2▸hz);exact ⟨iRv (by rwa [hq2,deq,show e-(t-1)-2=e-t-1 by omega] at hqr),hq2⟩
 have hi:Set.InjOn mz (Pt:Set _):=fun p1 h1 p2 h2 hz=>by
  rcases mem_filter.mp h1 with ⟨m1,s1⟩;have s2:=(mem_filter.mp h2).2
  rw[mem_product] at m1;have a1:=axP N (ySq hs1 hsd i m1.2)
  obtain ⟨b1,hmd1,hcb1,hu1,_,c11,c12,_,_⟩:=sp p1 h1;obtain ⟨b2,hmd2,_,hu2,_,c21,c22,_,_⟩:=sp p2 h2
  have cg1:m0∣b1*(A p1.2).1+b2*(A p2.2).1:=by simpa[pCn] using dvd_add c11 c21
  have cg2:m0∣b1*(A p1.2).2+b2*(A p2.2).2:=by simpa[pCn] using dvd_add c12 c22
  obtain ⟨dy1,hdy1,eY1,hy1,_,_⟩:=dS p1 h1;obtain ⟨dy2,hdy2,eY2,hy2,_,_⟩:=dS p2 h2
  rw[←hz] at eY2;set y1:=my p1;set y2:=my p2
  have ey:y1=y2:=by
   by_cases t0:t=0;exact (iN (by rwa [show dy1=0 by omega] at hy1)).trans (iN (by rwa [show dy2=0 by omega] at hy2)).symm
   rw[eY1,eY2] at cg1 cg2;obtain ⟨yc1,yc2⟩:=dAx cg1 cg2
   have dp0:m0∣pdet (A y1) (A y2):=hcb1.symm.dvd_of_dvd_mul_left <| by rw[←eDt b1 b2 (A y1) (A y2)];exact dvd_add (dvd_mul_of_dvd_left yc1 _) (dvd_mul_of_dvd_left yc2 _)
   exact eqD0 hy1 hy2 <| by
    by_contra hn;have hle:m0.natDegree<=(pdet (A y1) (A y2)).natDegree:=natDegree_le_of_dvd dp0 hn
    have hlt:(pdet (A y1) (A y2)).natDegree< dy1+dy2:=dDg hy1 hy2 hn
    have hdl:dy1+dy2<=L:=by have:dy1<=L/2:=hdy1;have:dy2<=L/2:=hdy2;omega
    exact absurd (lt_of_le_of_lt (hdm0▸hle) hlt) (by omega)
  have eY:p1.2=p2.2:=by rw[eY1,eY2,ey]
  have eb:b1=b2:=by
   have da:=cDv a1.2.2.2 (by rw[←eY,←add_mul] at cg1;exact cg1:m0∣(b1+b2)*(A p1.2).1) (by rw[←eY,←add_mul] at cg2;exact cg2:m0∣(b1+b2)*(A p1.2).2)
   refine pE ?_;by_cases L0:L=0
   have mo:m0=1:=eq_one_of_monic_natDegree_zero hm0 (by omega)
   rw[←hmd1,←hmd2,mo,modByMonic_one,modByMonic_one,add_zero]
   have mn1:m0≠1:=fun z=>L0 (by simpa[hdm0] using congrArg natDegree z)
   have lb:∀ x, x%ₘm0=x -> x.natDegree< L:=fun x hx=>by rw[←hx,←hdm0];exact natDegree_modByMonic_lt x hm0 mn1
   by_contra hn;have:=natDegree_le_of_dvd da hn;have:=lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (lb b1 hmd1) (lb b2 hmd2));omega
  have et:p1.1=p2.1:=by
   set g:=pt d p1.1+pt d p2.1
   have gsm:sm d (sg+1) (g*(A p1.2).1):=by have ha:=smA s1.1 s2.1;rw[←eY,pCn,←add_mul] at ha;exact ha
   have gm:g*m0=uF d p1.1 m0 b1+uF d p2.1 m0 b2:=by dsimp only[uF];rw[eb,pCn,←add_mul]
   refine ptInj d (pE ?_);by_contra gn
   have gl:(g*m0).natDegree<=L+k:=by rw[gm];have:=(dA (hu1.imp id Nat.lt_succ_of_le) (hu2.imp id Nat.lt_succ_of_le)).resolve_left (gm▸mul_ne_zero gn hm0.ne_zero);omega
   have hg:g.natDegree<=k:=Nat.le_of_add_le_add_right (calc g.natDegree+L=g.natDegree+m0.natDegree:=by rw[hdm0]
    _ = (g*m0).natDegree:=(natDegree_mul gn hm0.ne_zero).symm
    _ <= L+k:=gl
    _ = k+L:=add_comm _ _)
   have gc:g*(A p1.2).1≠0:=mul_ne_zero gn a1.1.ne_zero
   have gd:(g*(A p1.2).1).natDegree=g.natDegree+N:=by rw[natDegree_mul gn a1.1.ne_zero,a1.2.1]
   exact leadingCoeff_ne_zero.mpr gc (gsm _ (by rw[gd];omega) (by rw[gd];omega))
  exact Prod.ext et eY
 exact (card_le_card_of_injOn mz hm hi).trans (cZC (by omega) (by omega))
lemma pcoin:PropPcoin:=by
 intro d Ls Z hL s hsd hh;have hs1:1<=s:=by omega
 have hQ:∀ i:Fin 2, Qc d s Z i=Z.card*(Ys d s i).card:=fun i=>by
  set sg:=s-i.val;set N:=d-s+i.val
  have hf:((Z×ˢYs d s i)×ˢ(Z×ˢYs d s i)).filter (fun p=>smP d sg p.1 p.2)=(Z×ˢYs d s i).image fun p=>(p,p):=by
   ext ⟨p1,p2⟩;constructor
   intro hm;have pm:=(mem_filter.mp hm).1;have s0:=(mem_filter.mp hm).2;rw[mem_product] at pm
   have q1:=mem_product.mp pm.1;have q2:=mem_product.mp pm.2
   have Y1:=ySq hs1 hsd i q1.2;have Y2:=ySq hs1 hsd i q2.2;have a1:=axP N Y1;have a2:=axP N Y2
   have eY:p1.2=p2.2:=by
    by_contra hn;have dn:pdet (A p1.2) (A p2.2)≠0:=fun z=>hn (eqD0 Y1 Y2 z)
    have dl:(pdet (A p1.2) (A p2.2)).natDegree< Ls:=lt_of_lt_of_le (dDg Y1 Y2 dn) (by omega)
    exact hh p1.1 q1.1 _ dn dl (smMn (by omega) (cnA s0.1 s0.2 a2.2.1.le (a2.2.2.1.elim (fun h=>by simp[h.2]) (fun h=>h.2.le))))
   have et:p1.1=p2.1:=by dsimp only[smP] at s0;rw[←eY] at s0;exact ptInj d (cnB (by omega) (by omega) a1.1 a1.2.1 (a1.2.2.1.imp And.right And.right) a1.2.2.2 (ptDeg p1.1) (ptDeg p2.1) s0.1 s0.2)
   have ep:p1=p2:=Prod.ext et eY;subst ep;exact mem_image.mpr ⟨p1,pm.1,rfl⟩
   intro hm;rcases mem_image.mp hm with ⟨p,hp,he⟩
   have:p1=p:=(congrArg Prod.fst he).symm;have:p2=p:=(congrArg Prod.snd he).symm;subst_vars
   exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hp⟩,fun _ _ _=>by simp[p0],fun _ _ _=>by simp[p0]⟩
  unfold Qc;rw[hf,card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h),card_product]
 have hb:=bIq hs1 hsd Z;rw[Fin.sum_univ_two,hQ 0,hQ 1] at hb
 set x0:ℝ:=F s*(Ys d s 0).card;set x1:ℝ:=F (s-1)*(Ys d s 1).card
 have hfs:(F d:ℝ)=x0+x1:=by dsimp only[x0,x1];exact_mod_cast fSp hs1 hsd
 have hc2:√x0+√x1<=√2*√(F d):=by
  rw[hfs];refine (le_abs_self _).trans ?_;rw[←sqrt_sq_eq_abs,←sqrt_sq (by positivity:0<=√2*√(x0+x1))]
  exact sqrt_le_sqrt (by rw[mul_pow,sq_sqrt (by norm_num:(0:ℝ)<=2),sq_sqrt (by positivity)];nlinarith [sq_nonneg (√x0-√x1),sq_sqrt (by positivity:0<=x0),sq_sqrt (by positivity:0<=x1)])
 have sx:∀ i:Fin 2, √((F (s-i.val):ℝ)*((Z.card*(Ys d s i).card:ℕ):ℝ))=√Z.card*√((F (s-i.val):ℝ)*(Ys d s i).card):=fun _=>by rw[←sqrt_mul (by positivity)];congr 1;push_cast;ring
 rw[sx 0,sx 1] at hb;simp only[Fin.val_zero,Nat.sub_zero] at hb
 have hpw:(2:ℝ)^(s-1+1)<=(2:ℝ)^(s+1):=pow_le_pow_right₀ (by norm_num) (by omega)
 have hFp:(0:ℝ)< F d:=by exact_mod_cast Fp d
 have hsq:0< √(F d):=sqrt_pos.mpr hFp
 unfold r;rw[←sum_div,div_le_iff₀ hFp]
 calc (∑ t∈Z, |S d t|) <= (2:ℝ)^(s+1)*(√Z.card*√x0)+(2:ℝ)^(s+1)*(√Z.card*√x1):=le_trans hb (add_le_add le_rfl (mul_le_mul_of_nonneg_right hpw (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))))
  _ = (2:ℝ)^(s+1)*√Z.card*(√x0+√x1):=by ring
  _ <= (2:ℝ)^(s+1)*√Z.card*(√2*√(F d)):=by gcongr
  _ = (2:ℝ)^(s+1)*√2/√(F d)*√Z.card*(F d):=by field_simp[hsq.ne'];rw[sq_sqrt hFp.le]
lemma pMt:PropPM:=by
 intro d L k Z hk s t j hc hZ;have hs1:1<=s:=by omega
 have hsd:s<=d-1:=by omega
 have hQ:∀ i:Fin 2, (Qc d s Z i:ℝ)*(F (j+t):ℝ)<=9*(Z.card:ℝ)*((Ys d s i).card:ℝ)^2:=fun i=>by
  set N:=d-s+i.val
  have h1:Qc d s Z i<=(Z×ˢYs d s i).card*(3*F (N-j-t)):=by
   unfold Qc;rw[card_filter,sum_product_right]
   exact (sum_le_card_nsmul _ _ _ fun q hq=>by rw[←card_filter];exact lMBd (i:=i) hk rfl hc Z hZ q hq).trans_eq (smul_eq_mul _ _)
  have hm:F (N-j-t)*F (j+t)<=F N:=by simpa[show N-j-t+(j+t)=N by omega] using Fml (N-j-t) (j+t)
  exact_mod_cast (by
   rw[card_product] at h1
   calc Qc d s Z i*F (j+t) <= Z.card*(Ys d s i).card*(3*(F (N-j-t)*F (j+t))):=by nlinarith [Nat.mul_le_mul_right (F (j+t)) h1]
    _ <= Z.card*(Ys d s i).card*(3*(3*(Ys d s i).card)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_trans hm (yCd hs1 hsd i)))
    _ = 9*Z.card*(Ys d s i).card^2:=by ring)
 have hP:∀ n, (0:ℝ)< F n:=fun n=>by exact_mod_cast Fp n
 have hFj:=hP (j+t);have hFs:=hP (s-1);have hFd:=hP d
 have hdn:0< √((F (s-1):ℝ)*(F (j+t):ℝ)):=sqrt_pos.mpr (mul_pos hFs hFj)
 have hfs:(∑ i:Fin 2, (F (s-i.val):ℝ)*((Ys d s i).card:ℝ))=F d:=by rw[Fin.sum_univ_two];simp;exact_mod_cast (fSp hs1 hsd).symm
 unfold r;rw[←sum_div,div_le_iff₀ hFd]
 calc (∑ t∈Z, |S d t|) <= ∑ i:Fin 2, (2:ℝ)^(s-i.val+1)*√((F (s-i.val):ℝ)*(Qc d s Z i:ℝ)):=bIq hs1 hsd Z
  _ <= ∑ i:Fin 2, (3*(2:ℝ)^(s+1)/√((F (s-1):ℝ)*(F (j+t):ℝ)))*√Z.card*((F (s-i.val):ℝ)*((Ys d s i).card:ℝ)):=
   sum_le_sum fun i _=>by
    set f0:ℝ:=(F (s-i.val):ℝ);set y0:ℝ:=((Ys d s i).card:ℝ);set D:ℝ:=√((F (s-1):ℝ)*(F (j+t):ℝ))
    have hp:(2:ℝ)^(s-i.val+1)<=(2:ℝ)^(s+1):=pow_le_pow_right₀ (by norm_num) (by omega)
    have hm:(F (s-1):ℝ)<=f0:=by dsimp only[f0];exact_mod_cast Fm (by omega:s-1<=s-i.val)
    have hsq:f0*(Qc d s Z i:ℝ)*((F (s-1):ℝ)*(F (j+t):ℝ))<=(3*√Z.card*(f0*y0))^2:=
     calc _ = f0*(F (s-1):ℝ)*((Qc d s Z i:ℝ)*(F (j+t):ℝ)):=by ring
      _ <= f0*(F (s-1):ℝ)*(9*Z.card*y0^2):=mul_le_mul_of_nonneg_left (hQ i) (by positivity)
      _ <= f0^2*(9*Z.card*y0^2):=mul_le_mul_of_nonneg_right (by rw[sq];exact mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
      _ = _:=by rw[mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _)];ring
    have hrt:√(f0*(Qc d s Z i:ℝ))<=3*√Z.card*(f0*y0)/D:=by
     rw[le_div_iff₀ hdn,←sqrt_mul (by positivity),←sqrt_sq (by positivity:0<=3*√Z.card*(f0*y0))];exact sqrt_le_sqrt hsq
    calc _ <= (2:ℝ)^(s+1)*(3*√Z.card*(f0*y0)/D):=mul_le_mul hp hrt (sqrt_nonneg _) (by positivity)
     _ = _:=by ring
  _ = (3*(2:ℝ)^(s+1)/√((F (s-1):ℝ)*(F (j+t):ℝ)))*√Z.card*F d:=by rw[←mul_sum,hfs]
end Sec2
theorem sec2_prop_pcoin : PropPcoin := Sec2.pcoin
theorem sec2_prop_pM : PropPM := Sec2.pMt
namespace Sec3
open WithBot (bot_lt_coe coe_ne_bot add_lt_add_left)
open Subtype (val)
open Nat (cast_pos succ_ne_zero pow_le_pow_right mul_le_mul_left)
open Fintype (card_subtype card_pi card_fin)
open Units (mk0)
abbrev Y:=@Subtype.ext
abbrev uI:=@UniqueFactorizationMonoid.irreducible_iff_prime
abbrev mA:=@Real.multipliable_one_add_of_summable
abbrev fL:=@Finset.sum_le_sum_of_subset_of_nonneg
abbrev fI:=@Finite.injective_iff_surjective
abbrev nC:=@Nat.card_congr
abbrev eB:=@EuclideanDomain.gcdB
abbrev eL:=@EuclideanDomain.gcd_dvd_left
abbrev pE:=@Prod.ext
abbrev fC:=@Finset.card_insert_le
abbrev fJ:=@Function.Injective
abbrev nZ:=@Nat.cast_ne_zero
abbrev fD:=@Finset.disjoint_left
abbrev qM:=@Quotient.mk
abbrev Z:=ℚ
open Matrix (cons_val_zero cons_val_one)
open Fin (sum_univ_two)
open Finset (range prod_cons prod_nonneg sum_image cons_induction)
open Quotient (out_eq exists_rep)
open EuclideanDomain (gcdA)
open Ideal.Quotient (field)
open Subgroup (mem_centralizer_singleton_iff subset_closure closure centralizer)
open Finsupp (single_eq_of_ne)
open Filter.Eventually (of_forall)
open Function (Surjective)
abbrev kI:=Matrix (Fin 2) (Fin 2)
noncomputable abbrev oF:=@Fintype.ofFinite
abbrev P2:=(ZMod 2)[X]
abbrev sM {A B:Type*} [CommRing A] [CommRing B] (f:A →+* B):=Matrix.SpecialLinearGroup.map (n:=Fin 2) f
abbrev q0:=@Nat.card_eq_fintype_card
abbrev q2:=@UniqueFactorizationMonoid.prod_normalizedFactors
abbrev q4:=@PrincipalIdealRing.isMaximal_of_irreducible
abbrev q5:=@Ideal.Quotient.mk_surjective
abbrev q6:=@Subgroup.card_eq_card_quotient_mul_card_subgroup
abbrev q7:=@Finset.mem_insert_of_mem
abbrev q8:=@Finset.mem_insert_self
abbrev q9:=@Finset.dvd_prod_of_mem
abbrev qB:=@Finset.mem_filter
abbrev qG:=@Finset.mem_product
abbrev qd:=@Finset.mem_univ
abbrev qe:=@Finset.mem_range
abbrev qP:=@Finset.sum_eq_single
abbrev qg:=@Finset.prod_congr
abbrev qi:=@Finset.sum_congr
abbrev qq:=@Finset.sum_sub_distrib
abbrev qr:=@Finset.prod_dvd_prod_of_dvd
abbrev qs:=@Finset.sum_comm
abbrev qt:=@Finset.sum_le_sum
abbrev qu:=@Finset.mul_sum
abbrev qv:=@Finset.sum_mul
abbrev qw:=@Fintype.card_le_of_injective
abbrev qx:=@Fintype.card_congr
abbrev qz:=@Fintype.card_pos
abbrev qU:=@Matrix.mul_apply
abbrev qX:=@Matrix.one_apply_eq
abbrev qZ:=@Matrix.of_apply
abbrev qb:=@Matrix.det_fin_two
abbrev qj:=@WithBot.coe_lt_coe
abbrev qn:=@Multiset.mem_toFinset
abbrev qo:=@Multiset.count_pos
abbrev qD:=@Polynomial.degree_eq_natDegree
abbrev qQ:=@Polynomial.degree_modByMonic_lt
abbrev qF:=@Polynomial.modByMonic_add_div
abbrev qp:=@Polynomial.coeff_eq_zero_of_natDegree_lt
abbrev qC:=@dvd_pow_self
abbrev qK:=@pow_dvd_pow
abbrev qN:=@mul_inv_cancel
abbrev qO:=@inv_mul_cancel
abbrev Q4:=@Finset.card_univ
abbrev Q5:=@Finset.sum_const
abbrev Qf:=@Matrix.one_mul
abbrev Qh:=@Nat.min_eq_right
abbrev Qk:=@Nat.cast_pow
abbrev Ql:=@Nat.cast_ofNat
abbrev Qp:=@mul_assoc
abbrev Qq:=@mul_comm
abbrev Qr:=@add_assoc
abbrev Qs:=@add_comm
abbrev Qt:=@add_zero
abbrev Qu:=@zero_add
abbrev Qv:=@mul_zero
abbrev Qw:=@zero_mul
abbrev Qx:=@mul_one
abbrev Qy:=@one_mul
abbrev Qz:=@map_add
abbrev QA:=@map_mul
abbrev QB:=@map_one
abbrev QC:=@map_zero
abbrev QD:=@map_pow
abbrev QE:=@map_inv
abbrev QF:=@map_sub
abbrev QI:=@eq_zero_of_pow_eq_zero
abbrev QJ:=@isUnit_of_dvd_one
abbrev QK:=@Polynomial.leadingCoeff_ne_zero
abbrev QL:=@Polynomial.natDegree_le_of_dvd
abbrev QN:=@Polynomial.natDegree_pow
abbrev QO:=@Polynomial.natDegree_X
abbrev K0:=@Finset.card_insert_of_notMem
abbrev K1:=@Finset.card_singleton
abbrev K2:=@Finset.mem_insert
abbrev K5:=@Finset.sum_eq_zero
abbrev K6:=@Finset.card_le_univ
abbrev K7:=@Finset.mem_image
abbrev K8:=@Finset.prod_ne_zero_iff
abbrev Kf:=@pow_succ
abbrev Kg:=@pow_zero
abbrev Ki:=@pow_mul
abbrev Kj:=@pow_add
abbrev Kk:=@mul_pow
abbrev Km:=@sub_eq_zero
abbrev Kn:=@sub_self
abbrev Ko:=@sub_zero
abbrev Kp:=@mul_ne_zero
abbrev Kq:=@pow_ne_zero
abbrev Ku:=@Nat.cast_mul
abbrev Kv:=@Nat.cast_sub
abbrev Kw:=@Nat.eq_of_mul_eq_mul_left
abbrev Kz:=@Nat.sub_add_cancel
abbrev KC:=@Polynomial.coeff_add
abbrev KE:=@Polynomial.coeff_C_mul_X_pow
abbrev KG:=@dvd_sub
abbrev KI:=@dvd_mul_left
abbrev KJ:=@dvd_mul_right
abbrev KK:=@dvd_refl
abbrev KL:=@one_ne_zero
abbrev KM:=@zero_ne_one
noncomputable abbrev sP (p:(ZMod 2)[X]):=Ideal.span ({p}:Set (ZMod 2)[X])
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul normalizedFactors_pow normalizedFactors_irreducible)
open Finset (univ sum_range_succ sum_bij sum_empty sum_singleton sum_neg_distrib sum_div sum_product prod_mul_distrib prod_pow prod_union prod_bij prod_sum card_bij card_union_of_disjoint card_erase_of_mem card_image_of_injective card_product card_pos mem_biUnion mem_union mem_erase le_sup)
lemma jl {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (μ : Ω->ℝ) (P:Ω->Ω->ℝ) (n:ℕ) : matVec μ (matPow P (n+1))=matVec (matVec μ (matPow P n)) P:=by funext z;simp only [matVec,matPow,qu,qv,Qp];rw [qs]
lemma jw {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
 {π : Ω->ℝ} {P:Ω->Ω->ℝ} (hstat:matVec π P=π) (n:ℕ) :
 matVec π (matPow P n)=π:=by
 induction n with
 | zero => funext y;simp [matVec,matPow]
 | succ n ih => rw [jl,ih,hstat]
lemma jQ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
 {P:Ω->Ω->ℝ} (hrow:∀ x,∑ y,P x y=1) (n:ℕ) (x:Ω) :
 ∑ y,matPow P n x y=1:=by
 induction n generalizing x with
 | zero => simp [matPow]
 | succ n ih =>
  simp only [matPow];rw [qs];simp_rw [<- qu,hrow,Qx];exact ih x
lemma kf {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
 {P:Ω->Ω->ℝ} (hnn:∀ x y,0<=P x y) (n:ℕ) (x y:Ω) :
 0<=matPow P n x y:=by
 induction n generalizing x y with
 | zero => simp only [matPow];split_ifs <;> norm_num
 | succ n ih => exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hnn z y)
lemma kv {Ω : Type*} [Fintype Ω] {μ : Ω->ℝ} {P:Ω->Ω->ℝ} (hrow:∀ x,∑ y,P x y=1):∑ y,matVec μ P y=∑ x,μ x:=by simp only [matVec];rw [qs];simp_rw [<- qu,hrow,Qx]
theorem vz {Ω : Type*} [Fintype Ω] {Q:Ω->Ω->ℝ} {ν μ π : Ω->ℝ} {δ : ℝ} (hν_sum:∑ y,ν y=1) (hrow:∀ x,∑ y,Q x y=1) (hmin:∀ x y,δ*ν y<=Q x y) (hmass:∑ x,μ x=∑ x,π x) : l1Dist (matVec μ Q) (matVec π Q)<=(1 - δ)*l1Dist μ π:=by
 set R:Ω->Ω->ℝ:=fun x y => Q x y - δ*ν y;have h8:∀ x y,0<=R x y:=fun x y => sub_nonneg.mpr (hmin x y)
 have h7:∀ x,∑ y,R x y=1 - δ:=fun x => by simp only [R,qq,<- qu,hrow,hν_sum,Qx]
 have h9:∀ y,matVec μ Q y-matVec π Q y=∑ x,(μ x - π x)*R x y:=fun y => by
  simp only [matVec,R]
  have ya:∑ x,(μ x - π x)*(Q x y - δ*ν y) =
   ∑ x,(μ x*Q x y - π x*Q x y)-(∑ x,(μ x - π x))*(δ*ν y):=by
   simp only [sub_mul,mul_sub,qq,qv]
  rw [ya,qq (f:=μ) (g:=π),hmass,Kn,Qw,Ko,<- qq]
 unfold l1Dist
 calc ∑ y,|matVec μ Q y-matVec π Q y|
     = ∑ y,|∑ x,(μ x - π x)*R x y| := qi rfl fun y _ => by rw [h9 y]
   _ <= ∑ y,∑ x,|(μ x - π x)*R x y| := qt fun _ _ => Finset.abs_sum_le_sum_abs _ _
   _ = ∑ x,∑ y,|μ x - π x| * R x y:=by
       rw [qs]
       exact qi rfl fun _ _ => qi rfl fun _ _ => by rw [abs_mul,abs_of_nonneg (h8 _ _)]
   _ = ∑ x,|μ x - π x| * (1 - δ):=qi rfl fun x _ => by rw [<- qu,h7 x]
   _ = (1 - δ)*∑ x,|μ x - π x| := by rw [<- qv,Qq]
theorem vb {Ω : Type*} [Fintype Ω] {P:Ω->Ω->ℝ} {μ π : Ω->ℝ} (hnn:∀ x y,0<=P x y) (hrow:∀ x,∑ y,P x y=1) : l1Dist (matVec μ P) (matVec π P)<=l1Dist μ π:=by
 unfold l1Dist
 calc ∑ y,|matVec μ P y-matVec π P y|
     = ∑ y,|∑ x,(μ x - π x)*P x y| := qi rfl fun _ _ => by simp only [matVec,sub_mul,qq]
   _ <= ∑ y,∑ x,|(μ x - π x)*P x y| := qt fun _ _ => Finset.abs_sum_le_sum_abs _ _
   _ = ∑ x,∑ y,|μ x - π x| * P x y:=by
       rw [qs]
       exact qi rfl fun _ _ => qi rfl fun _ _ => by rw [abs_mul,abs_of_nonneg (hnn _ _)]
   _ = ∑ x,|μ x - π x| := qi rfl fun x _ => by rw [<- qu,hrow x,Qx]
theorem doeblin_tendsto_zero (Ω : Type) [Fintype Ω] [DecidableEq Ω] (P:Ω->Ω->ℝ) (π ν μ : Ω->ℝ) (K:ℕ) (δ : ℝ) (hK:0 < K) (hδ0:0 < δ) (hδ1:δ<=1) (hnn:∀ x y,0<=P x y) (hrow:∀ x,∑ y,P x y=1) (_hν_nn:∀ y,0<=ν y) (hν_sum:∑ y,ν y=1) (hstat:matVec π P=π) (hmin:∀ x y,δ*ν y<=matPow P K x y) (hmass:∑ x,μ x=∑ x,π x) : Filter.Tendsto (fun n:ℕ => l1Dist (matVec μ (matPow P n)) π) Filter.atTop (nhds 0):=by
 have h7:∀ a b,matVec μ (matPow P (a+b)) =
  matVec (matVec μ (matPow P a)) (matPow P b):=fun a b => by
  induction b with
  | zero => funext y;simp [matVec,matPow]
  | succ b ih => rw [show a+(b+1)=(a+b)+1 by ring,jl,ih,jl]
 have h8:∀ k:ℕ,
  l1Dist (matVec μ (matPow P (k*K))) π<=(1 - δ)^k*l1Dist μ π:=fun k => by
  induction k with
  | zero =>
   have : matVec μ (matPow P 0)=μ:=by funext y;simp [matVec,matPow]
   simp [this]
  | succ k ih =>
   rw [Nat.succ_mul,h7]
   calc l1Dist (matVec (matVec μ (matPow P (k*K))) (matPow P K)) π
       = l1Dist (matVec (matVec μ (matPow P (k*K))) (matPow P K)) (matVec π (matPow P K)):=by rw [jw hstat K]
     _ <= (1 - δ)*l1Dist (matVec μ (matPow P (k*K))) π :=
         vz hν_sum (jQ hrow K) hmin
           (by rw [kv (jQ hrow (k*K)),hmass])
     _ <= (1 - δ)*((1 - δ)^k*l1Dist μ π):=by gcongr
     _ = (1 - δ)^(k+1)*l1Dist μ π:=by ring
 have h9:∀ n:ℕ,l1Dist (matVec μ (matPow P n)) π<=(1 - δ)^(n/K)*l1Dist μ π:=fun n => by
  conv_lhs => rw [(Nat.div_add_mod' n K).symm]
  rw [h7]
  calc l1Dist (matVec (matVec μ (matPow P (n/K*K))) (matPow P (n % K))) π
      = l1Dist (matVec (matVec μ (matPow P (n/K*K))) (matPow P (n % K)))
          (matVec π (matPow P (n % K))):=by rw [jw hstat (n % K)]
    _ <= l1Dist (matVec μ (matPow P (n/K*K))) π :=
        vb (kf hnn (n % K)) (jQ hrow (n % K))
    _ <= (1 - δ)^(n/K)*l1Dist μ π:=h8 (n/K)
 refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) h9 ?_
 have ya:=tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith:(0:ℝ)<=1 - δ) (by linarith)
 have yb:Filter.Tendsto (fun n:ℕ => n/K) Filter.atTop Filter.atTop :=Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b*K,fun _ hn =>
  (Nat.le_div_iff_mul_le hK).mpr hn⟩
 simpa using (ya.comp yb).mul_const (l1Dist μ π)
abbrev zv:={P:P2 // Irreducible P}
abbrev zB:={m:P2 // m≠0}
abbrev jC:={m:P2 // Squarefree m/\m≠0}
noncomputable def z3 (P:zv):ℝ :=1/(((2:ℝ)^P.val.natDegree-1)*((2:ℝ)^P.val.natDegree+1)^2)
noncomputable def zs (P:zv):ℝ:=1/((2:ℝ)^(2*P.val.natDegree))
noncomputable def kz (P:zv):ℝ :=1-1/((2:ℝ)^P.val.natDegree*((2:ℝ)^P.val.natDegree+1))
lemma j2 (x:ZMod 2):x=0\/x=1:=by
 have hv:x.val=0\/x.val=1:=by have :=x.val_lt;omega
 rcases hv with h | h
 · left;exact (ZMod.val_eq_zero x).mp h
 · right;have :=ZMod.natCast_zmod_val x;rw [h] at this;simpa using this.symm
lemma z0 {x:ZMod 2} (hx:x≠0):x=1 :=
 (j2 x).resolve_left hx
lemma zV (x:ZMod 2):x+x=0:=by
 rcases j2 x with rfl | rfl
 · norm_num
 · exact (by decide:(1:ZMod 2)+1=0)
lemma zS (p:P2):p+p=0:=by ext k;simp [zV]
lemma vO (a b:ZMod 2):chi (a+b)=chi a*chi b:=by
 rcases j2 a with rfl | rfl <;> rcases j2 b with rfl | rfl
 · simp [chi]
 · simp [chi]
 · simp [chi]
 · simp only [chi,show (1:ZMod 2)+1=0 by decide,ite_true,KL,ite_false];norm_num
lemma vZ (a:ZMod 2):chi (a+1) = -chi a:=by rw [vO];simp [chi]
lemma jf (P:zv):0 < P.val.natDegree:=by
 by_contra h
 have h1:P.val=C (P.val.coeff 0):=eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (not_lt.mp h));have h7:P.val.coeff 0≠0:=fun hz => P.property.ne_zero (by rw [h1,hz,QC]);exact P.property.not_isUnit (by rw [h1];exact (isUnit_iff_ne_zero.mpr h7).map C)
lemma ja (P:zv):(2:ℝ)<=(2:ℝ)^P.val.natDegree :=
 calc (2:ℝ)=(2:ℝ)^1:=by norm_num
   _ <= (2:ℝ)^P.val.natDegree:=pow_le_pow_right₀ (by norm_num) (jf P)
lemma z4 (P:zv):0<=zs P:=by unfold zs;positivity
lemma vg (P:zv):0<=z3 P:=by unfold z3;have :=ja P;exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by positivity))
lemma vV (P:zv):zs P<=1/4:=by
 unfold zs;have hq:=ja P
 rw [show 2*P.val.natDegree=P.val.natDegree*2 by ring,Ki]
 exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
lemma jO (P:zv):zs P < 1:=lt_of_le_of_lt (vV P) (by norm_num)
lemma jr (P:zv):0 < 1-zs P:=sub_pos.mpr (jO P)
lemma vl (P:zv):(1-zs P)*(1+z3 P)=kz P:=by
 unfold zs z3 kz;have hq:(2:ℝ)<=(2:ℝ)^P.val.natDegree:=ja P
 have h7:(2:ℝ)^(2*P.val.natDegree)=((2:ℝ)^P.val.natDegree)^2:=by rw [show 2*P.val.natDegree=P.val.natDegree*2 by ring,Ki]
 rw [h7]
 have h0:(2:ℝ)^P.val.natDegree≠0:=by linarith
 have h1:(2:ℝ)^P.val.natDegree-1≠0:=by linarith
 have h2:(2:ℝ)^P.val.natDegree+1≠0:=by linarith
 field_simp;ring
lemma zT {u:P2} (hu:IsUnit u):u=1:=by have hc:=eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu);have h7:u.coeff 0≠0:=fun h => hu.ne_zero (by rw [hc,h,QC]);rw [hc,z0 h7,QB]
lemma zl {m:P2} : m.Monic↔m≠0 :=
 ⟨fun hm => hm.ne_zero,fun hne => z0 (QK.mpr hne)⟩
lemma zq {a b:P2} : Associated a b↔a=b :=
 ⟨fun ⟨u,hu⟩ => by rw [<- hu,zT u.isUnit,Qx],
  fun h => h ▸ Associated.refl a⟩
lemma js {a m:P2} : IsCoprime a m↔∀ d,d∣a->d∣m->IsUnit d:=by
 constructor
 · rintro ⟨u,v,huv⟩ d hda hdm;exact QJ (huv ▸ dvd_add (hda.trans (KI a u)) (hdm.trans (KI m v)))
 · intro h;have hu:=h (EuclideanDomain.gcd a m) (eL a m) (EuclideanDomain.gcd_dvd_right a m);have h1:=zT hu;refine ⟨gcdA a m,eB a m,?_⟩;have :=(EuclideanDomain.gcd_eq_gcd_ab a m).symm;rw [h1] at this;linear_combination this
lemma zm {m x y:P2} (hm:m.Monic) (h:m∣x-y) : x %ₘ m=y %ₘ m:=by
 have hd:m∣x %ₘ m-y %ₘ m:=by
  rw [show x %ₘ m-y %ₘ m=(x-y)-m*(x /ₘ m-y /ₘ m) by linear_combination qF x m-qF y m]
  exact KG h (KJ _ _)
 exact Km.mp (eq_zero_of_dvd_of_degree_lt hd (lt_of_le_of_lt (degree_sub_le _ _)
  (max_lt (qQ _ hm) (qQ _ hm))))
lemma zJ {m x:P2} (hm:m.Monic) (h:x.degree < m.degree) : x %ₘ m=x:=(modByMonic_eq_self_iff hm).mpr h
lemma vA {m x:P2} (hm:m.Monic):(x %ₘ m) %ₘ m=x %ₘ m :=
 zm hm ⟨-(x /ₘ m),by linear_combination qF x m⟩
lemma zo {m x d:P2} (hd:d∣m):d∣x %ₘ m↔d∣x:=by
 constructor
 · intro h;rw [<- qF x m];exact dvd_add h (hd.trans (KJ m _))
 · intro h
   rw [show x %ₘ m=x-m*(x /ₘ m) by linear_combination qF x m]
   exact KG h (hd.trans (KJ m _))
lemma zQ {m x:P2} : IsCoprime (x %ₘ m) m↔IsCoprime x m:=by simp only [js];exact forall_congr' fun _ => ⟨fun h h1 h2 => h ((zo h2).mpr h1) h2,fun h h1 h2 => h ((zo h2).mp h1) h2⟩
noncomputable def jL (d:ℕ):{m:zB // m.1.natDegree=d}≃(Fin d->ZMod 2) :=
 { toFun:=fun p i => p.1.1.coeff i.val
   invFun:=fun f => ⟨⟨X^d+∑ i:Fin d,C (f i)*X^i.val,fun hz => by
     have h7:=congrArg (fun p:P2 => p.coeff d) hz;simp only [KC,coeff_X_pow_self,coeff_zero,finsetSum_coeff,KE] at h7
     rw [K5 (fun i _ => by simp [ne_of_gt i.isLt]),Qt] at h7
     exact KL h7⟩,natDegree_eq_of_degree_eq_some (by
       rw [degree_add_eq_left_of_degree_lt (by
         rw [degree_X_pow]
         exact lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (bot_lt_coe d)).mpr
           fun i _ => lt_of_le_of_lt (degree_C_mul_X_pow_le i.val (f i)) (qj.mpr i.isLt))),degree_X_pow])⟩
   left_inv:=fun ⟨⟨p,hp⟩,hd⟩ => by
     dsimp only at hd;apply Y;apply Y;ext k;simp only [KC,coeff_X_pow,finsetSum_coeff,KE]
     by_cases hk:k < d
     · simp only [ne_of_lt hk,ite_false,Qu]
       rw [qP ⟨k,hk⟩ (fun b _ hb => by simp [show k≠b.val from fun h => hb (Fin.ext h.symm)])
         (fun h => absurd (qd _) h)];simp
     · by_cases heq:k=d
       · subst heq;rw [K5 (fun i _ => by simp [ne_of_gt i.isLt]),Qt,if_pos rfl]
         have h1:=z0 (QK.mpr hp);rw [leadingCoeff,hd] at h1;exact h1.symm
       · rw [K5 (fun i _ => by simp [show k≠i.val by omega]),Qt,if_neg heq]
         exact (qp (by omega)).symm
   right_inv:=fun f => by
     ext i;simp only [KC,coeff_X_pow,finsetSum_coeff,KE,ne_of_lt i.isLt,ite_false,Qu]
     rw [qP i (fun b _ hb => by simp [show i.val≠b.val from fun h => hb (Fin.ext h.symm)])
       (fun h => absurd (qd _) h)];simp}
noncomputable instance kt (d:ℕ):Fintype {m:zB // m.1.natDegree=d} :=Fintype.ofEquiv (Fin d->ZMod 2) (jL d).symm
lemma j3 (d:ℕ):Fintype.card {m:zB // m.1.natDegree=d}=2^d:=by rw [qx (jL d),card_pi,Finset.prod_const,Q4,card_fin,ZMod.card]
lemma zX : HasSum (fun m:zB => (1:ℝ)/(2:ℝ)^(2*m.1.natDegree)) 2:=by
 let f (m:zB):ℝ:=(1:ℝ)/(2:ℝ)^(2*m.1.natDegree)
 have h8:HasSum (fun d:ℕ => (1/2:ℝ)^d) 2:=by have :=hasSum_geometric_of_lt_one (by norm_num:(0:ℝ)<=1/2) (by norm_num:(1/2:ℝ) < 1);norm_num at this;exact this
 have hp:∀ d:ℕ,(2:ℝ)^d*((1:ℝ)/(2:ℝ)^(2*d))=(1/2:ℝ)^d:=fun d => by rw [show 2*d=d+d by ring,Kj,one_div_pow];field_simp
 have ya:∀ d:ℕ,∑ m:{m:zB // m.1.natDegree=d},f m.1=(1/2:ℝ)^d:=fun d => by rw [qi rfl (g:=fun _ => (1:ℝ)/(2:ℝ)^(2*d)) fun m _ => by simp only [f,m.2],Q5,Q4,j3,nsmul_eq_mul,Qk,Ql,hp]
 have h7:∀ s:Finset zB,∑ m∈s,f m<=2:=fun s => by
  let D:=s.sup fun m:zB => m.1.natDegree
  calc ∑ m∈s,f m<=∑ d∈range (D+1),∑ m∈s.filter (·.1.natDegree=d),f m:=by
        rw [<- Finset.sum_biUnion fun _ _ _ _ hab => fD.mpr fun _ ha hb => hab ((qB.mp ha).2.symm.trans (qB.mp hb).2)]
        exact fL (fun m hm => mem_biUnion.mpr ⟨m.1.natDegree,qe.mpr (Nat.lt_succ_of_le (le_sup (f:=fun x:zB => x.1.natDegree) hm)),qB.mpr ⟨hm,rfl⟩⟩) fun _ _ _ => by dsimp [f];positivity
    _ <= ∑ d∈range (D+1),(1/2:ℝ)^d:=qt fun d _ => by
        have yc:(s.filter (·.1.natDegree=d)).card<=2^d:=(Finset.card_le_card_of_injOn (fun m => if h:m.1.natDegree=d then ⟨m,h⟩ else (jL d).symm 0) (fun _ _ => qd _) fun a ha b hb heq => by simp only [(qB.mp ha).2,(qB.mp hb).2,↓reduceDIte] at heq;exact congrArg val heq).trans_eq (by rw [Q4,j3])
        rw [qi rfl (g:=fun _ => (1:ℝ)/(2:ℝ)^(2*d)) fun m hm => by simp only [f,(qB.mp hm).2],Q5,nsmul_eq_mul,<- hp d];gcongr;exact_mod_cast yc
    _ <= 2:=(h8.summable.sum_le_tsum (range (D+1)) fun _ _ => by positivity).trans_eq h8.tsum_eq
 have h9:=summable_of_sum_le (fun _ => by dsimp [f];positivity) h7
 have yd:2<=∑' m:zB,f m:=le_of_tendsto h8.tendsto_sum_nat (of_forall fun N => by
  let T:Finset zB:=(range N).biUnion fun d => (univ:Finset {m:zB // m.1.natDegree=d}).image val
  calc ∑ d∈range N,(1/2:ℝ)^d=∑ d∈range N,∑ m∈(univ:Finset {m:zB // m.1.natDegree=d}).image val,f m:=qi rfl fun d _ => by rw [sum_image fun _ _ _ _ h => Y h,ya d]
    _ = ∑ m∈T,f m:=(Finset.sum_biUnion fun _ _ _ _ hab => fD.mpr fun _ ha hb => by rcases K7.mp ha with ⟨x,_,rfl⟩;rcases K7.mp hb with ⟨y,_,hy⟩;exact hab (x.2.symm.trans (by rw [<- hy];exact y.2))).symm
    _ <= _:=h9.sum_le_tsum T fun _ _ => by dsimp [f];positivity)
 have yb:=h9.hasSum;rw [le_antisymm (le_of_tendsto h9.hasSum (of_forall h7)) yd] at yb;exact yb
lemma jR:Summable zs :=
 Summable.comp_injective (f:=fun m:zB => (1:ℝ)/(2:ℝ)^(2*m.1.natDegree))
  (i:=fun P:zv => (⟨P.val,P.property.ne_zero⟩ : zB))
  zX.summable (fun _ _ h => Y (congrArg (fun x:zB => x.1) h))
lemma vq:Summable z3 :=
 jR.of_nonneg_of_le vg fun P => by
  unfold z3 zs;set q:ℝ:=(2:ℝ)^P.val.natDegree
  have :=ja P;rw [show 2*P.val.natDegree=P.val.natDegree*2 by ring,Ki]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
noncomputable def ze:zB≃(zv →₀ ℕ) :=
 { toFun:=fun m => (normalizedFactors m.val).toFinsupp.comapDomain
     (fun P:zv => P.val) Subtype.val_injective.injOn
   invFun:=fun f => ⟨f.prod (fun P e => P.val^e),by
     rw [Finsupp.prod];exact K8.mpr fun P _ => Kq _ P.property.ne_zero⟩
   left_inv:=fun ⟨m,hm⟩ => Y <| by
     set nf:=normalizedFactors m
     have h7:(nf.toFinsupp.comapDomain (fun P:zv => P.val)
         Subtype.val_injective.injOn).prod (fun P e => P.val^e)=nf.prod:=by
       rw [show nf.prod=nf.toFinsupp.prod (fun p e => p^e) from Finset.prod_multiset_count nf,Finsupp.prod,Finsupp.prod];symm
       exact prod_bij (fun p hp => (⟨p,UniqueFactorizationMonoid.irreducible_of_normalized_factor p
         (qo.mp (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)))⟩ : zv))
         (fun _ hp => by simpa [Finsupp.mem_support_iff,Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp hp)
         (fun _ _ _ _ h => congrArg val h)
         (fun P hP => ⟨P.val,Finsupp.mem_support_iff.mpr
           (by simpa [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp hP),Y rfl⟩)
         (fun _ _ => rfl)
     exact h7.trans (zq.mp (q2 hm))
   right_inv:=fun f => by
     ext P;simp only [Finsupp.comapDomain_apply]
     change (normalizedFactors (f.prod (fun Q e => Q.val^e))).count P.val=f P
     have h8:normalizedFactors (f.prod (fun Q e => Q.val^e)) =
         ∑ Q∈f.support,Multiset.replicate (f Q) Q.val:=by
       rw [Finsupp.prod]
       induction f.support using cons_induction with
       | empty => simp
       | cons a s _ ih =>
         rw [prod_cons,Finset.sum_cons,normalizedFactors_mul (Kq _ a.property.ne_zero)
             (K8.mpr fun Q _ => Kq _ Q.property.ne_zero),ih,normalizedFactors_pow,normalizedFactors_irreducible a.property,zq.mp (normalize_associated a.val)]
         simp [Multiset.nsmul_singleton]
     rw [h8,Multiset.count_sum']
     by_cases hP:P∈f.support
     · rw [qP P (fun Q _ hQ => by simp [Multiset.mem_replicate,show P.val≠Q.val from fun h => hQ (Y h.symm)])
         (fun h => absurd hP h)];simp
     · rw [Finsupp.notMem_support_iff.mp hP]
       exact K5 fun Q hQ => by simp [Multiset.mem_replicate,show P.val≠Q.val from fun h => hP (Y h.symm ▸ hQ)]}
noncomputable def zj:jC≃Finset zv :=
 { toFun:=fun m => (ze ⟨m.val,m.property.2⟩).support
   invFun:=fun s => ⟨∏ P∈s,P.val,⟨by
     induction s using cons_induction with
     | empty => simp
     | cons a t ha ih =>
       rw [prod_cons]
       exact squarefree_mul_iff.mpr ⟨fun d hda hdb => by
         by_contra hdu
         have h7:Associated a.val d:=by
           rcases hda with ⟨c,hc⟩
           rcases a.property.isUnit_or_isUnit hc with h | h
           · exact absurd h hdu
           · exact ⟨h.unit⁻¹,by calc a.val*↑h.unit⁻¹=d*(↑h.unit*↑h.unit⁻¹):=by rw [hc,h.unit_spec,Qp]
               _ = d:=by simp⟩
         obtain ⟨b,hb,h9⟩:=((uI.mp a.property).dvd_finsetProd_iff
           (fun b:zv => b.val)).mp (h7.dvd_iff_dvd_left.mpr hdb)
         exact ha ((Y (zq.mp (a.property.associated_of_dvd b.property h9))) ▸ hb),a.property.squarefree,ih⟩,K8.mpr fun P _ => P.property.ne_zero⟩⟩
   left_inv:=fun ⟨m,hsq,hm⟩ => Y <| by
     set f:=ze ⟨m,hm⟩;have h8:f.prod (fun Q e => Q.val^e)=m :=congrArg val (ze.left_inv ⟨m,hm⟩);change ∏ P∈f.support,P.val=m;rw [<- h8,Finsupp.prod];refine qg rfl fun P hP => ?_
     have yb:f P<=1:=by
       by_contra h;push Not at h
       exact P.property.not_isUnit (hsq P.val (by
         rw [<- h8,Finsupp.prod]
         exact ((show P.val*P.val=P.val^2 by ring) ▸ qK P.val h).trans (q9 _ hP)))
     rw [le_antisymm yb (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hP)),pow_one]
   right_inv:=fun s => by
     have ya:ze ⟨∏ P∈s,P.val,K8.mpr fun P _ => P.property.ne_zero⟩ =∑ P∈s,Finsupp.single P 1:=ze.symm.injective (by
       rw [Equiv.symm_apply_apply];apply Y;change ∏ P∈s,P.val=(∑ P∈s,Finsupp.single P 1).prod (fun Q e => Q.val^e)
       induction s using cons_induction with
       | empty => simp
       | cons _ _ _ ih =>
         rw [prod_cons,Finset.sum_cons,ih];symm;rw [Finsupp.prod_add_index' (fun _ => Kg _) (fun _ _ _ => Kj _ _ _)];simp)
     ext P;change P∈(ze ⟨∏ P∈s,P.val,_⟩).support↔P∈s
     rw [ya,Finsupp.mem_support_iff,Finset.sum_apply']
     exact ⟨fun h => by by_contra hns;exact h (K5 fun Q hQ =>
         single_eq_of_ne (fun he => hns (he.symm ▸ hQ))),
       fun hP => by rw [qP P (fun _ _ hQ => single_eq_of_ne (Ne.symm hQ))
         (fun h => absurd hP h)];simp⟩}
lemma j1 {α : Type*} [DecidableEq α] {f:α->ℝ} (hf_nn:∀ a,0<=f a) (hf_sum:Summable f) (S:Finset α) : ∏ a∈S,(1+f a)<=∏' a:α,(1+f a):=by
 refine ge_of_tendsto (mA hf_sum).hasProd ?_
 rw [SummationFilter.unconditional_filter];refine Filter.mem_atTop_sets.mpr ⟨S,fun U hU => ?_⟩;change ∏ a∈S,(1+f a)<=∏ a∈U,(1+f a);rw [<- Finset.sdiff_union_of_subset hU,prod_union disjoint_sdiff_self_left]
 calc _ = 1*∏ a∈S,(1+f a):=(Qy _).symm
   _ <= _ := mul_le_mul_of_nonneg_right (Finset.one_le_prod fun a _ => by linarith [hf_nn a])
       (prod_nonneg fun a _ => by linarith [hf_nn a])
lemma jS {α : Type*} [DecidableEq α] {f:α->ℝ} (hf_nn:∀ a,0<=f a) (hf_sum:Summable f) : HasSum (fun s:Finset α => ∏ a∈s,f a) (∏' a:α,(1+f a)):=by
 have hm:=mA hf_sum
 have h9:∀ T:Finset (Finset α),∑ s∈T,∏ a∈s,f a<=∏' a:α,(1+f a):=fun T => by
  set S:=T.biUnion id
  exact (fL
   (fun s hs => Finset.mem_powerset.mpr fun a ha => mem_biUnion.mpr ⟨s,hs,ha⟩)
   (fun _ _ _ => prod_nonneg fun a _ => hf_nn a)).trans
   ((Finset.prod_one_add (f:=f) (s:=S)).symm.le.trans (j1 hf_nn hf_sum S))
 have h7:=summable_of_sum_le (fun _ => prod_nonneg fun a _ => hf_nn a) h9
 have ya:=le_antisymm (le_of_tendsto h7.hasSum (of_forall h9))
  (le_of_tendsto hm.hasProd (of_forall fun S => by rw [Finset.prod_one_add];exact h7.sum_le_tsum S.powerset (fun _ _ => prod_nonneg fun a _ => hf_nn a)))
 have h8:=h7.hasSum;rw [ya] at h8;exact h8
lemma vr:(∏' P:zv,(1-zs P))*2=1:=by
 have hm:Multipliable (fun P:zv => 1-zs P):=by simpa [sub_eq_add_neg] using mA jR.neg
 have h8:∀ f:zv →₀ ℕ,(1:ℝ)/(2:ℝ)^(2*(ze.symm f).1.natDegree)=f.prod (fun P e => zs P^e):=fun f => by
  have yg:(ze.symm f).1.natDegree=f.sum (fun P e => e*P.val.natDegree):=by change (f.prod (fun P e => P.val^e)).natDegree=_;rw [Finsupp.prod,Finsupp.sum,natDegree_prod _ _ (fun P _ => Kq _ P.property.ne_zero)];exact qi rfl fun P _ => QN P.val (f P)
  rw [yg,Finsupp.sum,Finsupp.prod,qu,show (2:ℝ)^(∑ P∈f.support,2*(f P*P.val.natDegree))=∏ P∈f.support,(2:ℝ)^(2*(f P*P.val.natDegree)) from (Finset.prod_pow_eq_pow_sum _ _ _).symm,one_div,<- Finset.prod_inv_distrib]
  exact qg rfl fun P _ => by unfold zs;rw [one_div,inv_pow,<- Ki];congr 2;ring
 have ya:∀ S:Finset zv,(∏ P∈S,(1-zs P)⁻¹)<=2:=fun S => by
  have h9:∀ P∈S,HasSum (fun e:ℕ => zs P^e) (1-zs P)⁻¹:=fun P _ => hasSum_geometric_of_lt_one (z4 P) (jO P);rw [qg rfl fun P hP => (h9 P hP).tsum_eq.symm]
  refine le_of_tendsto (f:=fun N:ℕ => ∏ P∈S,∑ e∈range (N+1),zs P^e) (tendsto_finsetProd S fun P hP => by rw [(h9 P hP).tsum_eq];exact (h9 P hP).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)) (of_forall fun N => ?_)
  rw [prod_sum];let h7:((P:zv)->P∈S->ℕ)->(zv →₀ ℕ):=fun g => ∑ P∈S.attach,Finsupp.single P.1 (g P.1 P.2);let yf:((P:zv)->P∈S->ℕ)->zB:=fun g => ze.symm (h7 g)
  have hsf:∀ (g:(P:zv)->P∈S->ℕ) (P:S),h7 g P.1=g P.1 P.2:=fun g P => by simp only [h7,Finset.sum_apply'];rw [qP P (fun _ _ hQ => single_eq_of_ne (fun h => hQ (Y h.symm))) (fun h => absurd (Finset.mem_attach S P) h)];simp
  have yd:Set.InjOn yf (S.pi (fun _ => range (N+1)):Set _):=fun _ _ _ _ heq => funext fun P => funext fun hP => by have :=congrArg (fun f:zv →₀ ℕ => f P) (ze.symm.injective heq);rwa [hsf _ ⟨P,hP⟩,hsf _ ⟨P,hP⟩] at this
  calc ∑ g∈S.pi (fun _ => range (N+1)),∏ P∈S.attach,zs P.1^g P.1 P.2
      = ∑ g∈S.pi (fun _ => range (N+1)),(1:ℝ)/(2:ℝ)^(2*(yf g).1.natDegree):=qi rfl fun g _ => by
        rw [h8 (h7 g),Finsupp.prod_of_support_subset _ (s:=S) (fun P hP => by by_contra hns;exact Finsupp.mem_support_iff.mp hP (by simp only [h7,Finset.sum_apply'];exact K5 fun Q _ => single_eq_of_ne (fun h => hns (h ▸ Q.2)))) _ (fun _ _ => Kg _),<- Finset.prod_attach S]
        exact qg rfl fun P _ => by rw [hsf g P]
    _ = ∑ m∈(S.pi (fun _ => range (N+1))).image yf,(1:ℝ)/(2:ℝ)^(2*m.1.natDegree):=(sum_image (f:=fun m:zB => (1:ℝ)/(2:ℝ)^(2*m.1.natDegree)) yd).symm
    _ <= 2:=(zX.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq zX.tsum_eq
 have yi:(1/2:ℝ)<=∏' P:zv,(1-zs P):=ge_of_tendsto hm.hasProd (of_forall fun S => by linarith [(inv_le_comm₀ (Finset.prod_pos fun P _ => jr P) (by norm_num:(0:ℝ) < 2)).mp (by rw [<- Finset.prod_inv_distrib];exact ya S)])
 have yj:∏' P:zv,(1-zs P)<=1/2:=by
  have ye:0 < ∏' P:zv,(1-zs P):=by linarith
  suffices h2:2<=(∏' P:zv,(1-zs P))⁻¹ by linarith [(le_inv_comm₀ (by norm_num:(0:ℝ) < 2) ye).mp h2]
  refine le_of_tendsto zX (of_forall fun T => ?_)
  set S:=T.biUnion fun m => (ze m).support;set N:=T.sup fun m => (ze m).support.sup (ze m);let h7:zB->((P:zv)->P∈S->ℕ):=fun m P _ => ze m P
  have yd:Set.InjOn h7 (T:Set zB):=fun m1 hm1 m2 hm2 heq => ze.injective (by
   ext P;by_cases hP:P∈S
   · exact congrFun (congrFun heq P) hP
   · have hz:∀ m∈T,ze m P=0:=fun m hm => by by_contra hn;exact hP (mem_biUnion.mpr ⟨m,hm,Finsupp.mem_support_iff.mpr hn⟩)
     rw [hz m1 hm1,hz m2 hm2])
  have yh:∑ m∈T,(1:ℝ)/(2:ℝ)^(2*m.1.natDegree)<=∏ P∈S,∑ e∈range (N+1),zs P^e:=by
   rw [prod_sum]
   calc _ = ∑ m∈T,∏ P∈S.attach,zs P.1^h7 m P.1 P.2:=qi rfl fun m hm => by conv_lhs => rw [<- ze.symm_apply_apply m,h8 (ze m),Finsupp.prod_of_support_subset _ (s:=S) (fun P hP => mem_biUnion.mpr ⟨m,hm,hP⟩) _ (fun _ _ => Kg _)];exact (Finset.prod_attach S _).symm
    _ = ∑ g∈T.image h7,∏ P∈S.attach,zs P.1^g P.1 P.2:=(sum_image (f:=fun g => ∏ P∈S.attach,zs P.1^g P.1 P.2) yd).symm
    _ <= _:=fL (fun g hg => by rcases K7.mp hg with ⟨m,hm,rfl⟩;rw [Finset.mem_pi];intro P _;rw [qe];by_cases hs:P∈(ze m).support <;> [exact Nat.lt_succ_of_le ((le_sup (f:=fun Q => ze m Q) hs).trans (le_sup (f:=fun x => (ze x).support.sup (ze x)) hm));simp [h7,Finsupp.notMem_support_iff.mp hs]]) (fun _ _ _ => prod_nonneg fun P _ => pow_nonneg (z4 P.1) _)
  have yb:∏ P∈S,∑ e∈range (N+1),zs P^e<=∏ P∈S,(1-zs P)⁻¹:=Finset.prod_le_prod (fun P _ => Finset.sum_nonneg fun _ _ => pow_nonneg (z4 P) _) (fun P _ => ((hasSum_geometric_of_lt_one (z4 P) (jO P)).summable.sum_le_tsum (range (N+1)) (fun _ _ => pow_nonneg (z4 P) _)).trans_eq (hasSum_geometric_of_lt_one (z4 P) (jO P)).tsum_eq)
  have yc:∏ P∈S,(1-zs P)⁻¹<=(∏' P:zv,(1-zs P))⁻¹:=by
   rw [Finset.prod_inv_distrib];refine inv_anti₀ ye (le_of_tendsto hm.hasProd ?_);rw [SummationFilter.unconditional_filter];refine Filter.mem_atTop_sets.mpr ⟨S,fun U hU => ?_⟩;change ∏ P∈U,(1-zs P)<=∏ P∈S,(1-zs P);rw [<- Finset.sdiff_union_of_subset hU,prod_union disjoint_sdiff_self_left]
   exact (mul_le_mul_of_nonneg_right (Finset.prod_le_one (fun P _ => (jr P).le) (fun P _ => by linarith [z4 P])) (prod_nonneg fun P _ => (jr P).le)).trans_eq (Qy _)
  exact (yh.trans yb).trans yc
 linarith [le_antisymm yj yi]
lemma vB:HasSum (fun m:jC => ∏ P∈zj m,z3 P) C₀:=by
 have h1:=jS vg vq
 have h8:∏' P:zv,(1+z3 P)=C₀:=by
  unfold C₀
  have h9:Multipliable (fun P:zv => 1-zs P):=by simpa [sub_eq_add_neg] using mA jR.neg
  have h7:(∏' P:zv,(1-zs P))*(∏' P:zv,(1+z3 P))=∏' P:zv,kz P:=by rw [<- h9.tprod_mul (mA vq)];congr 1;funext P;exact vl P
  have hh:∏' P:zv,(1-zs P)=1/2:=by linarith [vr]
  rw [hh] at h7;change _ = 2*∏' P:zv,kz P;linarith
 rw [h8] at h1;exact (zj.hasSum_iff (f:=fun s:Finset zv => ∏ P∈s,z3 P)).mpr h1
lemma vm (k:ℕ):fJ (polyOfTheta k):=fun _ _ h => by
 funext i;have hc:=congrArg (fun p:P2 => p.coeff (k-1-i.val)) h;simp only [polyOfTheta,finsetSum_coeff,KE] at hc
 rw [qP i (fun j _ hj => by simp [show k-1-i.val≠k-1-j.val by
  have :=i.isLt;have :=j.isLt;intro he;apply hj;ext;omega]) (fun h' => absurd (qd i) h'),
  qP i (fun j _ hj => by simp [show k-1-i.val≠k-1-j.val by have :=i.isLt;have :=j.isLt;intro he;apply hj;ext;omega]) (fun h' => absurd (qd i) h')] at hc
 simpa using hc
lemma vP (k:ℕ):(polysLt k).card=2^k:=by unfold polysLt;rw [card_image_of_injective _ (vm k),Q4,card_pi,Finset.prod_const,Q4,card_fin,ZMod.card]
lemma zw {k:ℕ} {p:P2} : p∈polysLt k↔p.degree < (k:WithBot ℕ):=by
 constructor
 · intro hp;rcases K7.mp hp with ⟨θ,_,rfl⟩
   exact lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (bot_lt_coe k)).mpr fun i _ =>
     lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (qj.mpr (by have hi:=i.isLt;exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega))))
 · intro hdeg;refine K7.mpr ⟨fun i => p.coeff (k-1-i.val),qd _,?_⟩;ext j;simp only [polyOfTheta,finsetSum_coeff,KE]
   by_cases hj:j < k
   · rw [qP ⟨k-1-j,by omega⟩ (fun i _ hi => by
       have hv:i.val < k:=i.isLt;have h7:j≠k-1-i.val:=fun he => hi (Fin.ext (by dsimp;omega));simp [h7])
       (fun h' => absurd (qd _) h')]
     simp [show k-1-(k-1-j)=j by omega]
   · rw [K5 fun i _ => by
       have hv:i.val < k:=i.isLt
       have h7:j≠k-1-i.val:=by have :=Nat.le_of_not_lt hj;omega
       simp [h7]]
     symm;by_cases hp:p=0
     · simp [hp]
     · rw [qD hp] at hdeg;exact qp (lt_of_lt_of_le (qj.mp hdeg) (Nat.le_of_not_lt hj))
lemma zd {m p:P2} (hm:m.Monic):p %ₘ m∈polysLt m.natDegree:=by rw [zw,<- qD hm.ne_zero];exact qQ p hm
lemma zk {m p:P2} (hm:m.Monic) (hp:p∈polysLt m.natDegree):p %ₘ m=p :=
 zJ hm (by rw [qD hm.ne_zero];exact zw.mp hp)
lemma jk {M:ℕ} {m:P2} : m∈monicLt M↔m.Monic/\m.natDegree < M:=by simp only [monicLt,qB,zw];exact ⟨fun ⟨hd,hm⟩ => ⟨hm,by rw [qD hm.ne_zero] at hd;exact qj.mp hd⟩,fun ⟨hm,hl⟩ => ⟨by rw [qD hm.ne_zero];exact qj.mpr hl,hm⟩⟩
lemma jF {m1 m2 p q:P2} : (∀ d,d∣p->d∣q->d∣m1*m2->IsUnit d)↔(∀ d,d∣p->d∣q->d∣m1->IsUnit d)/\(∀ d,d∣p->d∣q->d∣m2->IsUnit d) :=
 ⟨fun h => ⟨fun d hp hq hm1 => h d hp hq (hm1.trans (KJ _ _)),fun d hp hq hm2 => h d hp hq (hm2.trans (KI _ _))⟩,fun ⟨h1,h2⟩ d hp hq hmul => h2 d hp hq
  ((js.mpr fun e hed he1 => h1 e (hed.trans hp) (hed.trans hq) he1).dvd_of_dvd_mul_left hmul)⟩
lemma jt {m x y:P2} (hm:m.Monic) (h:m∣x-y):resMod m x=resMod m y:=by
 unfold resMod;split_ifs;· rfl
 · rw [zm hm h]
lemma jG {m:P2} (hm:m.Monic) (h0:m.natDegree=0):m=1 :=
 zT (by
  rw [eq_C_of_natDegree_eq_zero h0];exact (isUnit_iff_ne_zero.mpr fun hz => hm.ne_zero (by rw [eq_C_of_natDegree_eq_zero h0,hz,QC])).map C)
lemma z5 {p:P2} (h:p.degree < (0:WithBot ℕ)):p=0:=by
 by_contra hp;rw [qD hp] at h;exact absurd h (by simp)
lemma ka {m1 m2 u v x:P2} (hm1 : m1.Monic) (hm2 : m2.Monic) (huv:u*m2+v*m1=1):resMod (m1*m2) x=resMod m1 (u*x)+resMod m2 (v*x):=by
 by_cases hd1 : m1.natDegree=0
 · have h1:=jG hm1 hd1;subst h1
   have hv':resMod m2 (v*x)=resMod m2 x:=jt hm2 ⟨-u*x,by
     have hv:v-1 = -u*m2:=by linear_combination huv
     calc v*x-x=(v-1)*x:=by ring
       _ = m2*(-u*x):=by rw [hv];ring⟩
   have h0:resMod 1 (u*x)=0:=by simp [resMod]
   rw [Qy,h0,Qu,hv']
 · by_cases hd2 : m2.natDegree=0
   · have h2:=jG hm2 hd2;subst h2;have hu':resMod m1 (u*x)=resMod m1 x:=jt hm1 ⟨-v*x,by linear_combination huv*x⟩
     have h0:resMod 1 (v*x)=0:=by simp [resMod]
     rw [Qx,h0,Qt,hu']
   · set d1:=m1.natDegree;set d2:=m2.natDegree;set r1:=(u*x) %ₘ m1;set r2:=(v*x) %ₘ m2;set r:=r1*m2+r2*m1
     have h7:r1.degree < (d1 : WithBot ℕ):=by rw [<- qD hm1.ne_zero];exact qQ _ hm1
     have h8:r2.degree < (d2 : WithBot ℕ):=by rw [<- qD hm2.ne_zero];exact qQ _ hm2
     have h9:r.degree < (m1*m2).degree:=by
       rw [degree_mul,qD hm1.ne_zero,qD hm2.ne_zero];refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
       · exact (degree_mul_le _ _).trans_lt (by rw [qD hm2.ne_zero];exact WithBot.add_lt_add_right coe_ne_bot h7)
       · exact (degree_mul_le _ _).trans_lt (by
           rw [qD hm1.ne_zero,Qs r2.degree];exact add_lt_add_left coe_ne_bot h8)
     have yc:IsCoprime m1 m2:=⟨v,u,by linear_combination huv⟩;have ya:m1∣x-r :=⟨(u*x) /ₘ m1*m2+v*x-r2,by linear_combination -qF (u*x) m1*m2 - huv*x⟩;have yb:m2∣x-r :=⟨(v*x) /ₘ m2*m1+u*x-r1,by linear_combination -qF (v*x) m2*m1 - huv*x⟩
     have yd:x %ₘ (m1*m2)=r:=by rw [zm (hm1.mul hm2) (yc.mul_dvd ya yb)];exact zJ (hm1.mul hm2) h9
     have hc:∀ (p q:P2) (a b:ℕ),0 < a->p.degree < (a:WithBot ℕ)->q.Monic->q.natDegree=b ->
         (p*q).coeff (a+b-1)=p.coeff (a-1):=fun p q a b ha hp hq hqb => by
       rw [coeff_mul,qP (a-1,b) (fun ⟨i,j⟩ hij hne => by
         rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
         by_cases hja:b < j
         · have : q.coeff j=0:=qp (by rw [hqb];exact hja);dsimp only;rw [this,Qv]
         · have ye:a<=i:=by by_contra hlt;exact hne (pE (by omega) (by omega))
           have yf:p.coeff i=0:=by
             by_cases hp0:p=0;· simp [hp0]
             · rw [qD hp0] at hp;exact qp (lt_of_lt_of_le (qj.mp hp) ye)
           dsimp only;rw [yf,Qw]) (fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) h),<- hqb,hq.coeff_natDegree,Qx]
     have hd1':m1.natDegree≠0:=hd1;have hd2':m2.natDegree≠0:=hd2;unfold resMod;rw [natDegree_mul hm1.ne_zero hm2.ne_zero,if_neg (by omega),if_neg hd1',if_neg hd2',yd];simp only [r,KC]
     rw [hc r1 m2 d1 d2 (by omega) h7 hm2 rfl,show d1+d2 - 1=d2+d1 - 1 by omega,hc r2 m1 d2 d1 (by omega) h8 hm1 rfl]
lemma jD {m1 m2 u v a b:P2} (hm1 : m1.Monic) (hm2 : m2.Monic) (huv:u*m1+v*m2=1) (ha:a∈polysLt m1.natDegree) (hb:b∈polysLt m2.natDegree) : let c:=(u*m1*b+v*m2*a) %ₘ (m1*m2)
 c %ₘ m1=a/\c %ₘ m2=b:=by
 dsimp only
 have h1:m1∣(u*m1*b+v*m2*a) %ₘ (m1*m2)-a :=⟨u*b-u*a-m2*((u*m1*b+v*m2*a) /ₘ (m1*m2)),by
  calc (u*m1*b+v*m2*a) %ₘ (m1*m2)-a
      = (u*m1*b+v*m2*a)-(m1*m2)*((u*m1*b+v*m2*a) /ₘ (m1*m2))-a:=by linear_combination qF (u*m1*b+v*m2*a) (m1*m2)
    _ = u*m1*b+(1-u*m1)*a-(m1*m2)*((u*m1*b+v*m2*a) /ₘ (m1*m2))-a:=by rw [show v*m2=1-u*m1 by linear_combination huv]
    _ = m1*(u*b-u*a-m2*((u*m1*b+v*m2*a) /ₘ (m1*m2))):=by ring⟩
 have h2:m2∣(u*m1*b+v*m2*a) %ₘ (m1*m2)-b :=⟨v*a-v*b-m1*((u*m1*b+v*m2*a) /ₘ (m1*m2)),by
  calc (u*m1*b+v*m2*a) %ₘ (m1*m2)-b
      = (u*m1*b+v*m2*a)-(m1*m2)*((u*m1*b+v*m2*a) /ₘ (m1*m2))-b:=by linear_combination qF (u*m1*b+v*m2*a) (m1*m2)
    _ = (1-v*m2)*b+v*m2*a-(m1*m2)*((u*m1*b+v*m2*a) /ₘ (m1*m2))-b:=by rw [show u*m1=1-v*m2 by linear_combination huv]
    _ = m2*(v*a-v*b-m1*((u*m1*b+v*m2*a) /ₘ (m1*m2))):=by ring⟩
 exact ⟨(zm hm1 h1).trans (zk hm1 ha),(zm hm2 h2).trans (zk hm2 hb)⟩
lemma jb {m1 m2 a b:P2} (hm1 : m1.Monic) (hm2 : m2.Monic) (hcop:IsCoprime m1 m2) (ha:a∈polysLt (m1*m2).natDegree) (hb:b∈polysLt (m1*m2).natDegree) (h1:a %ₘ m1=b %ₘ m1) (h2:a %ₘ m2=b %ₘ m2):a=b:=by
 have h7:m1∣a-b:=⟨a /ₘ m1 - b /ₘ m1,by linear_combination -qF a m1+qF b m1+h1⟩;have h8:m2∣a-b:=⟨a /ₘ m2 - b /ₘ m2,by linear_combination -qF a m2+qF b m2+h2⟩
 exact Km.mp (eq_zero_of_dvd_of_degree_lt (hcop.mul_dvd h7 h8) (by
  rw [qD (hm1.mul hm2).ne_zero];exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (zw.mp ha) (zw.mp hb))))
lemma vc {m1 m2 a:P2} (hm1:m1.Monic) (hm2:m2.Monic) (hcop:IsCoprime m1 m2) (ha:IsCoprime a (m1*m2)) : ∃ a1 a2:P2,IsCoprime a1 m1/\IsCoprime a2 m2/\ramanujanAvg (m1*m2) a=ramanujanAvg m1 a1*ramanujanAvg m2 a2:=by
 rcases hcop with ⟨u,v,huv⟩;have hcop':IsCoprime m1 m2:=⟨u,v,huv⟩;let h7 (x y:P2):=(u*m1*y+v*m2*x) %ₘ (m1*m2)
 have h8:∀ f:P2×P2->ℝ,∑ pq∈PrimSet (m1*m2),f pq=∑ p1∈PrimSet m1,∑ p2∈PrimSet m2,f (h7 p1.1 p2.1,h7 p1.2 p2.2):=fun f => by
  rw [<- Finset.sum_product']
  refine sum_bij (fun pq _ => ((pq.1 %ₘ m1,pq.2 %ₘ m1),(pq.1 %ₘ m2,pq.2 %ₘ m2))) (fun pq hpq => by simp only [PrimSet,qB,qG] at hpq ⊢;have ⟨h1,h2⟩:=(jF (m1:=m1) (m2:=m2)).mp hpq.2;exact ⟨⟨⟨zd hm1,zd hm1⟩,fun d d1 d2 dm => h1 d ((zo dm).mp d1) ((zo dm).mp d2) dm⟩,⟨⟨zd hm2,zd hm2⟩,fun d d1 d2 dm => h2 d ((zo dm).mp d1) ((zo dm).mp d2) dm⟩⟩) (fun x hx y hy hxy => by simp only [PrimSet,qB,qG] at hx hy;exact pE (jb hm1 hm2 hcop' hx.1.1 hy.1.1 (congrArg (·.1.1) hxy) (congrArg (·.2.1) hxy)) (jb hm1 hm2 hcop' hx.1.2 hy.1.2 (congrArg (·.1.2) hxy) (congrArg (·.2.2) hxy))) (fun ⟨p1,p2⟩ hp => by simp only [qG,PrimSet,qB] at hp;have ⟨hp1,hp2⟩:=jD hm1 hm2 huv hp.1.1.1 hp.2.1.1;have ⟨hq1,hq2⟩:=jD hm1 hm2 huv hp.1.1.2 hp.2.1.2;exact ⟨(h7 p1.1 p2.1,h7 p1.2 p2.2),qB.mpr ⟨qG.mpr ⟨zd (hm1.mul hm2),zd (hm1.mul hm2)⟩,(jF (m1:=m1) (m2:=m2)).mpr ⟨fun d d1 d2 dm => hp.1.2 d (by rwa [<- hp1,zo dm]) (by rwa [<- hq1,zo dm]) dm,fun d d1 d2 dm => hp.2.2 d (by rwa [<- hp2,zo dm]) (by rwa [<- hq2,zo dm]) dm⟩⟩,by simp [h7,hp1,hp2,hq1,hq2]⟩) (fun pq hpq => by
   simp only [PrimSet,qB,qG] at hpq;have yb:∀ z∈polysLt (m1*m2).natDegree,h7 (z %ₘ m1) (z %ₘ m2)=z:=fun z hz => by have ⟨h1,h2⟩:=jD (a:=z %ₘ m1) (b:=z %ₘ m2) hm1 hm2 huv (zd hm1) (zd hm2);exact jb hm1 hm2 hcop' (zd (hm1.mul hm2)) hz h1 h2
   exact congrArg f (pE (yb pq.1 hpq.1.1).symm (yb pq.2 hpq.1.2).symm))
 have yc:(PrimSet (m1*m2)).card=(PrimSet m1).card*(PrimSet m2).card:=by have h:=h8 (fun _ => (1:ℝ));simp only [Q5,nsmul_eq_mul,Qx] at h;exact_mod_cast h
 have ya:IsCoprime v m1:=⟨m2,u,by linear_combination huv⟩;have h9:IsCoprime u m2:=⟨m1,v,by linear_combination huv⟩;refine ⟨v*a,u*a,ya.mul_left (IsCoprime.of_mul_right_left ha),h9.mul_left (IsCoprime.of_mul_right_right ha),?_⟩;unfold ramanujanAvg;rw [yc,h8]
 have yd:∑ p1∈PrimSet m1,∑ p2∈PrimSet m2,chi (resMod (m1*m2) (a*h7 p1.1 p2.1))=(∑ p1∈PrimSet m1,chi (resMod m1 (v*a*p1.1)))*(∑ p2∈PrimSet m2,chi (resMod m2 (u*a*p2.1))):=by rw [qv];refine qi rfl fun p1 _ => ?_;rw [qu];refine qi rfl fun p2 _ => ?_;have ye:resMod (m1*m2) (a*h7 p1.1 p2.1)=resMod (m1*m2) (a*(u*m1*p2.1+v*m2*p1.1)):=jt (hm1.mul hm2) ⟨-a*((u*m1*p2.1+v*m2*p1.1) /ₘ (m1*m2)),by dsimp only [h7];linear_combination a*qF (u*m1*p2.1+v*m2*p1.1) (m1*m2)⟩;rw [ye,ka hm1 hm2 (by linear_combination huv:v*m2+u*m1=1),vO];have h1:resMod m1 (v*(a*(u*m1*p2.1+v*m2*p1.1)))=resMod m1 (v*a*p1.1):=jt hm1 ⟨v*a*u*p2.1-v*a*u*p1.1,by linear_combination v*a*p1.1*huv⟩;have h2:resMod m2 (u*(a*(u*m1*p2.1+v*m2*p1.1)))=resMod m2 (u*a*p2.1):=jt hm2 ⟨u*a*v*p1.1-u*a*v*p2.1,by linear_combination u*a*p2.1*huv⟩;rw [h1,h2]
 rw [yd,Ku,mul_inv];ring
lemma vW (a:P2):ramanujanAvg 1 a=1:=by
 have hp:PrimSet 1={(0,0)}:=by
  ext ⟨p,q⟩;simp only [PrimSet,natDegree_one,qB,qG,zw,Nat.cast_zero,Finset.mem_singleton,Prod.mk.injEq]
  exact ⟨fun ⟨⟨hp,hq⟩,_⟩ => ⟨z5 hp,z5 hq⟩,
   fun ⟨hp,hq⟩ => by subst hp;subst hq;exact ⟨⟨by simp,by simp⟩,fun _ _ _ hd => QJ hd⟩⟩
 unfold ramanujanAvg;rw [hp];simp [resMod,chi]
lemma vJ {P a:P2} (hP:Irreducible P) (ha:IsCoprime a P) : ramanujanAvg P a = -1/((2:ℝ)^(2*P.natDegree)-1):=by
 have hm:P.Monic:=zl.mpr hP.ne_zero;set d:=P.natDegree;have hd:0 < d:=jf ⟨P,hP⟩
 have h9:PrimSet P=(polysLt d ×ˢ polysLt d).erase (0,0):=by
  ext ⟨p,q⟩;simp only [PrimSet,qB,mem_erase,ne_eq,Prod.mk.injEq,not_and]
  refine ⟨fun ⟨hm',hpr⟩ => ⟨fun hp hq => hP.not_isUnit (hpr P (hp ▸ dvd_zero _) (hq ▸ dvd_zero _) (KK P)),hm'⟩,
   fun ⟨hne,hm'⟩ => ⟨hm',fun e he1 he2 heP => by
    by_contra hnu;rcases heP with ⟨c,hc⟩
    rcases hP.isUnit_or_isUnit hc with h | h;· exact hnu h
    have yc:(h.unit:P2)=c:=h.unit_spec
    have ye:P∣e:=⟨↑h.unit⁻¹,by
     have yh:c*↑h.unit⁻¹=1:=by have :=Units.mul_inv h.unit;rwa [yc] at this
     calc e=e*1:=(Qx e).symm
       _ = e*(c*↑h.unit⁻¹):=by rw [yh]
       _ = (e*c)*↑h.unit⁻¹:=(Qp _ _ _).symm
       _ = P*↑h.unit⁻¹:=by rw [hc]⟩
    simp only [qG,zw] at hm'
    exact hne (eq_zero_of_dvd_of_degree_lt (ye.trans he1) (by rw [qD hm.ne_zero];exact hm'.1))
     (eq_zero_of_dvd_of_degree_lt (ye.trans he2) (by rw [qD hm.ne_zero];exact hm'.2))⟩⟩
 have yd:((0:P2),(0:P2))∈polysLt d ×ˢ polysLt d :=qG.mpr ⟨zw.mpr (by simp),zw.mpr (by simp)⟩
 have yb:(PrimSet P).card=2^(2*d)-1:=by rw [h9,card_erase_of_mem yd,card_product,vP,show 2*d=d+d by ring,Kj]
 have h8:∑ p∈polysLt d,chi (resMod P (a*p))=0:=by
  rcases ha with ⟨u,v,huv⟩
  let s:P2->P2:=fun p => (p+u*X^(d-1)) %ₘ P
  have h7:∀ p∈polysLt d,s (s p)=p:=fun p hp =>
   (zm hm ⟨-((p+u*X^(d-1)) /ₘ P),by
    dsimp only [s];linear_combination qF (p+u*X^(d-1)) P+zS (u*X^(d-1))⟩).trans
    (zk hm hp)
  have ya:∀ p,resMod P (a*s p)=resMod P (a*p)+1:=fun p => by
   have yf:(a*s p) %ₘ P=(a*p) %ₘ P+X^(d-1) :=(zm hm ⟨-a*((p+u*X^(d-1)) /ₘ P)+(a*p) /ₘ P-v*X^(d-1),by
    dsimp only [s];linear_combination a*qF (p+u*X^(d-1)) P-qF (a*p) P+X^(d-1)*huv⟩).trans
    (zJ hm (by
     rw [qD hm.ne_zero]
     refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (by
      rw [degree_X_pow];exact qj.mpr (Nat.sub_lt hd Nat.one_pos)))
     rw [<- qD hm.ne_zero];exact qQ _ hm))
   unfold resMod;rw [if_neg (show P.natDegree≠0 from ne_of_gt hd),if_neg (show P.natDegree≠0 from ne_of_gt hd),yf,KC];change _ + (X^(d-1)).coeff (d-1)=_ + 1;rw [coeff_X_pow_self]
  have hbij:∑ p∈polysLt d,chi (resMod P (a*s p))=∑ p∈polysLt d,chi (resMod P (a*p)) :=sum_bij (fun p _ => s p) (fun _ _ => zd hm)
   (fun x hx y hy he => by rw [<- h7 x hx,<- h7 y hy,he])
   (fun p hp => ⟨s p,zd hm,h7 p hp⟩) (fun _ _ => rfl)
  have hneg:∑ p∈polysLt d,chi (resMod P (a*s p)) = -∑ p∈polysLt d,chi (resMod P (a*p)):=by rw [<- sum_neg_distrib];exact qi rfl fun p _ => by rw [ya,vZ]
  linarith
 have yg:∑ pq∈PrimSet P,chi (resMod P (a*pq.1)) = -1:=by rw [h9,Finset.sum_erase_eq_sub yd,sum_product];simp only [Q5,nsmul_eq_mul,Qv];rw [<- qu,h8,Qv];unfold resMod;rw [if_neg (ne_of_gt hd)];simp [chi]
 unfold ramanujanAvg;rw [yb,yg,Kv (Nat.one_le_pow _ _ (by omega)),Qk,Ql,Nat.cast_one];ring
lemma jT {P a:P2} {e:ℕ} (hP:Irreducible P) (he:2<=e) (ha:IsCoprime a (P^e)) : ramanujanAvg (P^e) a=0:=by
 have yc:P.Monic:=zl.mpr hP.ne_zero;have hm:(P^e).Monic:=yc.pow e;set d:=P.natDegree;have hd:0<d:=jf ⟨P,hP⟩
 have yh:P^e=P^(e-1)*P:=by rw [<- Kf,Kz (by omega)]
 rcases IsCoprime.of_mul_right_left (show IsCoprime a (P*P^(e-1)) by rwa [<- pow_succ',Kz (by omega)]) with ⟨u,v,huv⟩
 set δ:=P^(e-1)*((u*X^(d-1)) %ₘ P);let s:P2×P2->P2×P2:=fun pq => ((pq.1+δ) %ₘ (P^e),pq.2);have hPδ:P∣δ:=(qC P (by omega:e-1≠0)).trans (KJ _ _)
 have h8:∀ pq∈PrimSet (P^e),s pq∈PrimSet (P^e):=fun pq hpq => by
  simp only [PrimSet,qB,qG] at hpq ⊢;refine ⟨⟨zd hm,hpq.1.2⟩,fun g hg1 hg2 hgm => ?_⟩;by_contra hnu;obtain ⟨k,_,hk⟩:=(dvd_prime_pow (uI.mp hP) e).mp hgm
  have yd:P∣g:=by rw [zq.mp hk];exact qC P (by rintro rfl;exact hnu (by rw [zq.mp hk,Kg];exact isUnit_one))
  exact hP.not_isUnit (hpq.2 P (by simpa using KG ((zo (qC P (by omega))).mp (yd.trans hg1)) hPδ) (yd.trans hg2) (qC P (by omega)))
 have h7:∀ pq∈PrimSet (P^e),s (s pq)=pq:=fun pq hpq => by simp only [PrimSet,qB,qG] at hpq;exact pE ((zm hm ⟨-((pq.1+δ) /ₘ (P^e)),by dsimp only [s];linear_combination qF (pq.1+δ) (P^e)+zS δ⟩).trans (zk hm hpq.1.1)) rfl
 have h9:∀ pq,resMod (P^e) (a*(s pq).1)=resMod (P^e) (a*pq.1)+1:=fun pq => by
  have yi:(a*(s pq).1) %ₘ (P^e)=(a*pq.1) %ₘ (P^e)+P^(e-1)*X^(d-1):=by
   have yf:P^e∣a*(s pq).1-((a*pq.1) %ₘ (P^e)+P^(e-1)*X^(d-1)):=⟨-a*((pq.1+δ) /ₘ (P^e))+(a*pq.1) /ₘ (P^e)-a*((u*X^(d-1)) /ₘ P)-v*X^(d-1),by
    dsimp only [s,δ];have h1:=qF (pq.1+P^(e-1)*((u*X^(d-1)) %ₘ P)) (P^e);have h2:=qF (a*pq.1) (P^e);have h3:=qF (u*X^(d-1)) P;have hpe':P^(e-1)*P=P^e:=yh.symm;linear_combination a*h1-h2+a*P^(e-1)*h3-a*((u*X^(d-1)) /ₘ P)*hpe'-v*X^(d-1)*hpe'+P^(e-1)*X^(d-1)*huv⟩
   rw [zm hm yf];exact zJ hm (lt_of_le_of_lt (degree_add_le _ _) (max_lt (qQ _ hm) (by rw [yh,degree_mul,degree_mul];exact add_lt_add_left (by rw [qD (Kq _ hP.ne_zero)];exact coe_ne_bot) (by rw [degree_X_pow,qD yc.ne_zero];exact qj.mpr (Nat.sub_lt hd Nat.one_pos)))))
  have yg:e*P.natDegree≠0:=Nat.mul_ne_zero (by omega) (ne_of_gt hd)
  have yj:e*d-1=(e-1)*d+(d-1):=by rw [show e*d=(e-1)*d+d by rw [<- Nat.add_one_mul,Kz (by omega)]];omega
  unfold resMod;rw [QN,if_neg yg,if_neg yg,yi,KC,yj,coeff_mul_X_pow,<- QN P (e-1),(yc.pow (e-1)).coeff_natDegree]
 have hbij:∑ pq∈PrimSet (P^e),chi (resMod (P^e) (a*(s pq).1))=∑ pq∈PrimSet (P^e),chi (resMod (P^e) (a*pq.1)):=sum_bij (fun pq _ => s pq) h8 (fun x hx y hy he => by rw [<- h7 x hx,<- h7 y hy,he]) (fun x hx => ⟨s x,h8 x hx,h7 x hx⟩) (fun _ _ => rfl)
 have hneg:∑ pq∈PrimSet (P^e),chi (resMod (P^e) (a*(s pq).1))=-∑ pq∈PrimSet (P^e),chi (resMod (P^e) (a*pq.1)):=by rw [<- sum_neg_distrib];exact qi rfl fun pq _ => by rw [h9,vZ]
 unfold ramanujanAvg;rw [show ∑ pq∈PrimSet (P^e),chi (resMod (P^e) (a*pq.1))=0 by linarith,Qv]
lemma j4 {m a:P2} (hm:m.Monic) (ha:IsCoprime a m) : ramanujanAvg m a=if hsq:Squarefree m then ∏ P∈zj ⟨m,hsq,hm.ne_zero⟩,(-1/((2:ℝ)^(2*P.val.natDegree)-1)) else 0:=by
 by_cases hsq:Squarefree m
 · rw [dif_pos hsq]
   have ya:∀ (s:Finset zv) (b:P2),IsCoprime b (∏ P∈s,P.val)->ramanujanAvg (∏ P∈s,P.val) b=∏ P∈s,(-1/((2:ℝ)^(2*P.val.natDegree)-1)):=fun s => by
    induction s using cons_induction with
    | empty => intro b _;simp [vW]
    | cons P t hPt ih =>
     intro b hb;rw [prod_cons,prod_cons];have yl:=zl.mpr P.property.ne_zero;have yw:(∏ Q∈t,Q.val).Monic:=zl.mpr (K8.mpr fun (Q:zv) _ => Q.property.ne_zero)
     have yb:IsCoprime P.val (∏ Q∈t,Q.val):=(uI.mp P.property).coprime_iff_not_dvd.mpr fun hdvd => by obtain ⟨Q,hQ,yu⟩:=((uI.mp P.property).dvd_finsetProd_iff (fun Q:zv => Q.val)).mp hdvd;exact hPt (Y (zq.mp (P.property.associated_of_dvd Q.property yu)) ▸ hQ)
     rw [prod_cons] at hb;obtain ⟨b1,b2,hb1,hb2,yr⟩:=vc yl yw yb hb;rw [yr,vJ P.property hb1,ih b2 hb2]
   have yd:m=∏ P∈zj ⟨m,hsq,hm.ne_zero⟩,P.val:=(congrArg val (zj.left_inv ⟨m,hsq,hm.ne_zero⟩)).symm;exact (congrArg (fun p => ramanujanAvg p a) yd).trans (ya _ a (yd ▸ ha))
 · rw [dif_neg hsq]
   obtain ⟨P,hP,yt⟩:∃ P:P2,Irreducible P/\P*P∣m:=by
    obtain ⟨x,yo,yy⟩:∃ x:P2,x*x∣m/\¬ IsUnit x:=by by_contra h;push Not at h;exact hsq h
    have yx:x≠0:=fun hz => hm.ne_zero (by simpa [hz] using yo)
    have yn:0<x.natDegree:=by by_contra h0;have hc:=eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (not_lt.mp h0));exact yy (hc ▸ (isUnit_iff_ne_zero.mpr fun hz => yx (by rw [hc,hz,QC])).map C)
    obtain ⟨P,hP,yq⟩:=exists_irreducible_of_natDegree_pos yn;exact ⟨P,hP,(mul_dvd_mul yq yq).trans yo⟩
   set e:=(normalizedFactors m).count P;have h7:normalize P=P:=zq.mp (normalize_associated P);have yf:(normalizedFactors m).prod=m:=zq.mp (q2 hm.ne_zero)
   have yi:normalizedFactors m=Multiset.replicate e P+(normalizedFactors m).filter (·≠P):=by
    ext x;by_cases hx:x=P
    · subst hx;simp [e]
    · rw [Multiset.count_add,Multiset.count_replicate,if_neg (Ne.symm hx),Qu,Multiset.count_filter_of_pos (p:=fun y => y≠P) hx]
   obtain ⟨m',hm'⟩:P^e∣m:=by rw [<- yf,yi,Multiset.prod_add,Multiset.prod_replicate];exact KJ _ _
   have hne_m':m'≠0:=fun hz => hm.ne_zero (by rw [hm',hz,Qv])
   have yv:2<=e:=by
    rcases yt with ⟨q,hq⟩;have yj:q≠0:=fun hz => hm.ne_zero (by rw [hq,hz,Qv])
    have h8:(normalizedFactors m).count P=(normalizedFactors P+(normalizedFactors P+normalizedFactors q)).count P:=by congr 1;rw [hq,Qp,normalizedFactors_mul hP.ne_zero (Kp hP.ne_zero yj),normalizedFactors_mul hP.ne_zero yj]
    rw [normalizedFactors_irreducible hP,h7] at h8;change 2<=(normalizedFactors m).count P;rw [h8];simp
   have ye:¬ P∣m':=fun ⟨q,hq⟩ => by
    have h8:=congrArg (fun s:Multiset P2 => s.count P) (show normalizedFactors m=normalizedFactors (P^e)+normalizedFactors m' by rw [hm',normalizedFactors_mul (Kq _ hP.ne_zero) hne_m'])
    rw [normalizedFactors_pow,normalizedFactors_irreducible hP,h7,hq,normalizedFactors_mul hP.ne_zero (fun hz => hne_m' (by rw [hq,hz,Qv])),normalizedFactors_irreducible hP,h7] at h8;simp [e,Multiset.nsmul_singleton] at h8;omega
   obtain ⟨a1,a2,ha1,_,h9⟩:=vc ((zl.mpr hP.ne_zero).pow e) (zl.mpr hne_m') ((IsCoprime.pow_left_iff (by omega:0<e)).mpr ((uI.mp hP).coprime_iff_not_dvd.mpr ye)) (hm' ▸ ha)
   rw [show ramanujanAvg m a=ramanujanAvg (P^e) a1*ramanujanAvg m' a2 by rw [<- h9,<- hm'],jT hP yv ha1,Qw]
lemma vn {m:P2} (hsq:Squarefree m) (hm:m.Monic) : (coprimeLt m).card=∏ P∈zj ⟨m,hsq,hm.ne_zero⟩,(2^P.val.natDegree-1):=by
 have yc:∀ m1 m2 : P2,m1.Monic->m2.Monic->IsCoprime m1 m2 ->
  (coprimeLt (m1*m2)).card=(coprimeLt m1).card*(coprimeLt m2).card:=fun m1 m2 hm1 hm2 h8 => by
  rcases h8 with ⟨u,v,huv⟩;have hcop':IsCoprime m1 m2:=⟨u,v,huv⟩
  rw [<- card_product]
  refine card_bij (fun a _ => (a %ₘ m1,a %ₘ m2))
   (fun a ha => by
    simp only [coprimeLt,qB] at ha
    exact qG.mpr
     ⟨qB.mpr ⟨zd hm1,zQ.mpr (IsCoprime.of_mul_right_left ha.2)⟩,qB.mpr ⟨zd hm2,zQ.mpr (IsCoprime.of_mul_right_right ha.2)⟩⟩)
   (fun a ha b hb hab => jb hm1 hm2 hcop' (qB.mp ha).1 (qB.mp hb).1
    (congrArg Prod.fst hab) (congrArg Prod.snd hab))
   (fun ⟨a1,a2⟩ hp => by
    simp only [qG,coprimeLt,qB] at hp;have ⟨hc1,hc2⟩:=jD hm1 hm2 huv hp.1.1 hp.2.1;set c:=(u*m1*a2+v*m2*a1) %ₘ (m1*m2)
    exact ⟨c,qB.mpr ⟨zd (hm1.mul hm2),IsCoprime.mul_right (zQ.mp (hc1.symm ▸ hp.1.2))
     (zQ.mp (hc2.symm ▸ hp.2.2))⟩,pE hc1 hc2⟩)
 have h7:∀ s:Finset zv,(coprimeLt (∏ P∈s,P.val)).card=∏ P∈s,(2^P.val.natDegree-1):=by
  intro s
  induction s using cons_induction with
  | empty =>
   have h1:coprimeLt (1:P2)={0}:=by
    ext a;simp only [coprimeLt,natDegree_one,qB,zw,Nat.cast_zero,Finset.mem_singleton]
    exact ⟨fun ⟨hd,_⟩ => z5 hd,fun ha => ⟨by simp [ha],isCoprime_one_right⟩⟩
   simp [h1]
  | cons P t hPt ih =>
   rw [prod_cons,prod_cons];have yd:=zl.mpr P.property.ne_zero
   have yf:(∏ Q∈t,Q.val).Monic:=zl.mpr
    (K8.mpr fun (Q:zv) _ => Q.property.ne_zero)
   have h8:IsCoprime P.val (∏ Q∈t,Q.val) :=
    (uI.mp P.property).coprime_iff_not_dvd.mpr fun hdvd => by
     obtain ⟨Q,hQ,ye⟩:=((uI.mp P.property).dvd_finsetProd_iff
      (fun Q:zv => Q.val)).mp hdvd
     exact hPt (Y (zq.mp (P.property.associated_of_dvd Q.property ye)) ▸ hQ)
   rw [yc P.val _ yd yf h8,ih];congr 1
   have h9:coprimeLt P.val=(polysLt P.val.natDegree).erase 0:=by
    ext a;simp only [coprimeLt,qB,mem_erase,ne_eq]
    exact ⟨fun ⟨ha,hc⟩ => ⟨fun h0 => P.property.not_isUnit (isCoprime_zero_left.mp (h0 ▸ hc)),ha⟩,fun ⟨hne,ha⟩ => ⟨ha,((uI.mp P.property).coprime_iff_not_dvd.mpr
     fun hdvd => hne (eq_zero_of_dvd_of_degree_lt hdvd (by rw [qD yd.ne_zero];exact zw.mp ha))).symm⟩⟩
   have yb:(0:P2)∈polysLt P.val.natDegree :=zw.mpr (by rw [degree_zero];exact bot_lt_coe _);rw [h9,card_erase_of_mem yb,vP]
 have ya:m=∏ P∈zj ⟨m,hsq,hm.ne_zero⟩,P.val :=(congrArg val (zj.left_inv ⟨m,hsq,hm.ne_zero⟩)).symm
 calc (coprimeLt m).card
     = (coprimeLt (∏ P∈zj ⟨m,hsq,hm.ne_zero⟩,P.val)).card:=congrArg (fun p => (coprimeLt p).card) ya
   _ = ∏ P∈zj ⟨m,hsq,hm.ne_zero⟩,(2^P.val.natDegree-1):=h7 _
lemma jg {m:P2} (hm:m.Monic) : ∑ a∈coprimeLt m,(ramanujanAvg m a)^2=if hsq:Squarefree m then ∏ P∈zj ⟨m,hsq,hm.ne_zero⟩,z3 P else 0:=by
 by_cases hsq:Squarefree m
 · rw [dif_pos hsq,qi rfl fun a ha => by rw [j4 hm (qB.mp ha).2,dif_pos hsq],
     Q5,nsmul_eq_mul,vn hsq hm,<- prod_pow,Nat.cast_prod,<- prod_mul_distrib]
   refine qg rfl fun P _ => ?_
   unfold z3;have hq:(2:ℝ)<=(2:ℝ)^P.val.natDegree:=ja P
   have hm1:(2:ℝ)^P.val.natDegree-1≠0:=by linarith
   have hp1:(2:ℝ)^P.val.natDegree+1≠0:=by linarith
   rw [Kv (Nat.one_le_pow _ _ (by omega)),Qk,Ql,Nat.cast_one,
     show 2*P.val.natDegree=P.val.natDegree*2 by ring,Ki,
     show ((2:ℝ)^P.val.natDegree)^2-1=((2:ℝ)^P.val.natDegree-1)*((2:ℝ)^P.val.natDegree+1) by ring]
   field_simp
 · rw [dif_neg hsq]
   exact K5 fun a ha => by rw [j4 hm (qB.mp ha).2,dif_neg hsq,zero_pow (by omega)]
lemma tendsto_L_C0:Filter.Tendsto L Filter.atTop (nhds C₀):=by
 have h9:=vB;rw [Metric.tendsto_atTop];intro ε hε
 have yb:∀ M:ℕ,L M<=C₀:=fun M => by
  let h8:{m:P2 // m∈(monicLt M).filter Squarefree}->jC :=fun m => ⟨m.1,(qB.mp m.2).2,(jk.mp (qB.mp m.2).1).1.ne_zero⟩;let T:Finset jC:=((monicLt M).filter Squarefree).attach.image h8
  have ya:L M=∑ m∈T,∏ P∈zj m,z3 P:=by
   unfold L
   rw [<- Finset.sum_filter_of_ne (p:=Squarefree) (fun m hm hne => by
    by_contra hnsq;rw [jg (jk.mp hm).1,dif_neg hnsq] at hne;exact hne rfl),<- Finset.sum_attach ((monicLt M).filter Squarefree)]
   symm
   change ∑ m∈((monicLt M).filter Squarefree).attach.image h8,∏ P∈zj m,z3 P=_
   rw [sum_image (g:=h8) (f:=fun m:jC => ∏ P∈zj m,z3 P)
    (fun _ _ _ _ h => Y (congrArg (fun x:jC => x.1) h))]
   exact qi rfl fun m _ => by rw [jg (jk.mp (qB.mp m.2).1).1,dif_pos (qB.mp m.2).2]
  rw [ya];exact (h9.summable.sum_le_tsum T (fun _ _ => prod_nonneg fun P _ => vg P)).trans_eq h9.tsum_eq
 have h7:∀ᶠ T:Finset jC in (SummationFilter.unconditional jC).filter,∑ m∈T,∏ P∈zj m,z3 P∈Metric.ball C₀ ε :=h9.eventually (Metric.ball_mem_nhds C₀ hε)
 rw [SummationFilter.unconditional_filter] at h7
 rcases Filter.mem_atTop_sets.mp h7 with ⟨T,hT⟩
 have hlow:C₀ - ε < ∑ m∈T,∏ P∈zj m,z3 P:=by have h:∑ m∈T,∏ P∈zj m,z3 P∈Metric.ball C₀ ε:=hT T (Finset.Subset.refl T);rw [Metric.mem_ball,Real.dist_eq,abs_lt] at h;linarith
 refine ⟨T.sup (fun m => m.1.natDegree)+1,fun M hM => ?_⟩
 rw [Real.dist_eq,abs_lt];refine ⟨?_,by linarith [yb M]⟩
 have hsub:∑ m∈T,∏ P∈zj m,z3 P<=L M :=
  calc _ = ∑ p∈T.image (fun m:jC => m.1),∑ a∈coprimeLt p,(ramanujanAvg p a)^2:=by
          rw [sum_image (f:=fun p:P2 => ∑ a∈coprimeLt p,(ramanujanAvg p a)^2)
            (fun _ _ _ _ h => Y h)]
          exact qi rfl fun m _ => by rw [jg (zl.mpr m.2.2),dif_pos m.2.1]
    _ <= L M:=fL (fun p hp => by
          rcases K7.mp hp with ⟨m,hm,rfl⟩
          exact jk.mpr ⟨zl.mpr m.2.2,
            lt_of_le_of_lt (le_sup (f:=fun x:jC => x.1.natDegree) hm) (by omega)⟩)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
 linarith
lemma vs {m q:P2} (hm:m.Monic) {u:P2×P2} (hu:u∈PrimSet m):primStep m q u∈PrimSet m:=by simp only [PrimSet,qB,qG] at hu ⊢;refine ⟨⟨zd hm,zd hm⟩,fun d hd1 hd2 hdm => ?_⟩;have h2:=(zo hdm).mp hd2;exact hu.2 d h2 (by simpa using KG ((zo hdm).mp hd1) (h2.trans (KI u.1 q))) hdm
lemma prim_aperiodic (m:P2) (hm:m.Monic) (d:ℕ) (φ : P2×P2->ZMod d) (hd:0 < d) (hstep:∀ u∈PrimSet m,∀ q:P2,(q.natDegree=1\/q.natDegree=2)->φ (primStep m q u)=φ u+(q.natDegree:ZMod d)):d=1:=by
 have yb:(X:P2).natDegree=1:=QO
 have hdX1:(X+1:P2).natDegree=1:=by rw [natDegree_add_eq_left_of_natDegree_lt (by simp)];exact QO
 have h7:(X^2:P2).natDegree=2:=natDegree_X_pow 2
 have ya:(X^2+X:P2).natDegree=2:=by rw [natDegree_add_eq_left_of_natDegree_lt (by simp)];exact natDegree_X_pow 2
 have h9:∀ (a c:P2) (u:P2×P2),u∈PrimSet m ->(a.natDegree=1\/a.natDegree=2)->(a+c).natDegree=a.natDegree ->
  φ ((u.1+c*u.2) %ₘ m,u.2)=φ u:=fun a c u hu ha hac => by
  have hu':=hu;simp only [PrimSet,qB,qG] at hu';let v:P2×P2:=(u.2,(u.1+a*u.2) %ₘ m)
  have hv:v∈PrimSet m:=qB.mpr
   ⟨qG.mpr ⟨hu'.1.2,zd hm⟩,fun e he1 he2 hem =>
    hu'.2 e (by simpa using KG ((zo hem).mp he2) (he1.trans (KI u.2 a))) he1 hem⟩
  have ye:primStep m a v=u:=pE
   ((zm hm ⟨-((u.1+a*u.2) /ₘ m),by
    dsimp only [v];linear_combination qF (u.1+a*u.2) m+zS (a*u.2)⟩).trans
    (zk hm hu'.1.1))
   (zk hm hu'.1.2)
  have h8:primStep m (a+c) v=((u.1+c*u.2) %ₘ m,u.2):=pE
   (zm hm ⟨-((u.1+a*u.2) /ₘ m),by
    dsimp only [v];linear_combination qF (u.1+a*u.2) m+zS (a*u.2)⟩)
   (zk hm hu'.1.2)
  have h1:=hstep v hv a ha;rw [ye] at h1;have h2:=hstep v hv (a+c) (hac ▸ ha);rw [h8,hac] at h2;linear_combination h2-h1
 have hS:∀ u∈PrimSet m,φ (u.2,u.1)=φ u+1:=fun u hu => by
  have hu':=hu;simp only [PrimSet,qB,qG] at hu';have h1:=hstep u hu X (Or.inl yb);have h2:=h9 (X^2) X (primStep m X u) (vs hm hu) (Or.inr h7) (ya.trans h7.symm)
  have h8:(((primStep m X u).1+X*(primStep m X u).2) %ₘ m,(primStep m X u).2)=(u.2,u.1):=by
   simp only [primStep,zk hm hu'.1.1]
   exact pE ((zm hm ⟨-((X*u.1+u.2) /ₘ m),by
    have yd:=qF (X*u.1+u.2) m
    calc ((X*u.1+u.2) %ₘ m+X*u.1)-u.2
        = (X*u.1+u.2) %ₘ m-u.2+X*u.1:=by ring
      _ = (X*u.1-m*((X*u.1+u.2) /ₘ m))+X*u.1:=by linear_combination yd
      _ = (X*u.1+X*u.1)-m*((X*u.1+u.2) /ₘ m):=by ring
      _ = -(m*((X*u.1+u.2) /ₘ m)):=by rw [zS,zero_sub]
      _ = m*(-((X*u.1+u.2) /ₘ m)):=by rw [mul_neg]⟩).trans
    (zk hm hu'.1.2)) rfl
  rw [h8,h1,yb] at h2;simpa using h2
 set u0 : P2×P2:=(1 %ₘ m,0)
 have hu0 : u0∈PrimSet m:=qB.mpr
  ⟨qG.mpr ⟨zd hm,zw.mpr (by rw [degree_zero];exact bot_lt_coe _)⟩,fun _ he1 _ hem => QJ ((zo hem).mp he1)⟩
 have hu₀':(u0.2,u0.1)∈PrimSet m:=by have h1:=(qB.mp hu0).1;have h2:=(qB.mp hu0).2;rw [qG] at h1;exact qB.mpr ⟨qG.mpr ⟨h1.2,h1.1⟩,fun e he1 he2 hem => h2 e he2 he1 hem⟩
 have h2:(2:ZMod d)=0:=by have h:=hS u0 hu0;have h':=hS (u0.2,u0.1) hu₀';dsimp only at h';linear_combination -h-h'
 have h3:(3:ZMod d)=0:=by
  have h:=hS u0 hu0;have h':=hstep (u0.2,u0.1) hu₀' (X^2) (Or.inr h7)
  have h8:primStep m (X^2) (u0.2,u0.1)=u0:=by simp [primStep,u0,vA hm]
  rw [h8,h7,h] at h';linear_combination -h'
 have yc:(1:ZMod d)=0:=by linear_combination h3-h2
 by_contra hne
 have : Fact (1 < d):=⟨by omega⟩;have :=congrArg ZMod.val yc;rw [ZMod.val_one,ZMod.val_zero] at this;omega
namespace Sec3D
open Polynomial Matrix
abbrev R (m:P2):=P2 ⧸ sP m
noncomputable abbrev mk (m:P2):P2 →+* R m :=Ideal.Quotient.mk (sP m)
abbrev V (A:Type*) [CommRing A]:=Matrix.SpecialLinearGroup (Fin 2) A
lemma zh {m x:P2} : mk m x=0↔m∣x:=by rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
lemma zA {m x y:P2} : mk m x=mk m y↔m∣x-y:=by rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
lemma z8 {m x:P2} : mk m (x %ₘ m)=mk m x :=
 zA.mpr ⟨-(x /ₘ m),by linear_combination qF x m⟩
lemma zc {A:Type*} [CommRing A] (h2:(2:A)=0) (x:A):x+x=0:=by
 calc x+x=(2:A)*x:=by ring
   _ = 0:=by rw [h2,Qw]
lemma jc {A:Type*} [CommRing A] (h2:(2:A)=0) (x:A):-x=x :=
 (eq_neg_of_add_eq_zero_left (zc h2 x)).symm
lemma jd {A:Type*} [CommRing A] (h2:(2:A)=0) (x y:A):x-y=x+y:=by rw [sub_eq_add_neg,jc h2]
lemma zr {A:Type*} [CommRing A] (h2:(2:A)=0) (x y:A) : (x+y)^2=x^2+y^2:=by
 calc (x+y)^2=x^2+(x*y+x*y)+y^2:=by ring
   _ = x^2+y^2:=by rw [zc h2,Qt]
lemma jU:(2:P2)=0:=by
 rw [show (2:P2)=C (2:ZMod 2) by exact (map_ofNat C 2).symm,
  show (2:ZMod 2)=0 by decide,QC]
lemma za (m:P2):(2:R m)=0:=by rw [<- map_ofNat (mk m) 2,jU,QC]
lemma jm {A B:Type*} [CommRing A] [CommRing B] (f:A →+* B) (h2:(2:A)=0) : (2:B)=0:=by rw [<- map_ofNat f 2,h2,QC]
lemma ji {m:P2} (hm:m.Monic):Finite (R m):=by
 refine Finite.of_surjective (fun p:polysLt m.natDegree => mk m p.1) fun x => ?_
 obtain ⟨p,rfl⟩:=q5 x;refine ⟨⟨p %ₘ m,?_⟩,z8⟩;unfold polysLt;refine K7.mpr ⟨fun i => (p %ₘ m).coeff (m.natDegree-1-i.val),qd _,?_⟩;ext j;simp only [polyOfTheta,finsetSum_coeff,KE]
 by_cases hj:j < m.natDegree
 · rw [qP ⟨m.natDegree-1-j,by omega⟩ (fun i _ hi => by
     have hv:=i.isLt;have h8:j≠m.natDegree-1-i.val:=fun he => hi (Fin.ext (by dsimp;omega));simp [h8])
     (fun h => absurd (qd _) h)]
   simp [show m.natDegree-1-(m.natDegree-1-j)=j by omega]
 · rw [K5 fun i _ => by have hv:=i.isLt;simp [show j≠m.natDegree-1-i.val by omega]]
   symm
   by_cases h0:p %ₘ m=0;· simp [h0]
   · have h7:=qQ p hm;rw [qD h0,qD hm.ne_zero] at h7;exact qp (lt_of_lt_of_le (qj.mp h7) (Nat.le_of_not_lt hj))
section ElemMat
variable {A:Type*} [CommRing A]
def E (g:V A):kI A:=g.1
@[simp] lemma zE (g h:V A):E (g*h)=E g*E h:=rfl
@[simp] lemma jV:E (1:V A)=1:=rfl
@[simp] lemma kQ (X:kI A) (h:X.det=1):E ⟨X,h⟩=X:=rfl
abbrev cZ:=@mem_centralizer_singleton_iff
abbrev qI:=@QuotientGroup.eq
lemma mE {A:Type*} [CommRing A] {g h:V A} (e:g=h) (i j:Fin 2):E g i j=E h i j:=congrFun (congrFun (congrArg E e) i) j
@[simp] lemma j8 {B:Type*} [CommRing B] (f:A →+* B) (g:V A) (i j:Fin 2) : E (sM f g) i j=f (E g i j):=rfl
lemma zn {g h:V A} (h00:E g 0 0=E h 0 0) (h01:E g 0 1=E h 0 1) (h10:E g 1 0=E h 1 0) (h11:E g 1 1=E h 1 1):g=h:=by ext i j;fin_cases i <;> fin_cases j <;> assumption
lemma zx (h2:(2:A)=0) (g:V A) : E g 0 0*E g 1 1+E g 0 1*E g 1 0=1:=by have :=g.2;rw [qb,jd h2] at this;exact this
def U (_h2:(2:A)=0) (x:A):V A :=
 ⟨!![1,x;0,1],by simp [qb]⟩
def L (_h2:(2:A)=0) (x:A):V A :=
 ⟨!![1,0;x,1],by simp [qb]⟩
def S (h2:(2:A)=0):V A :=
 ⟨!![0,1;1,0],by simp [qb,jc h2]⟩
def D (u:Aˣ):V A :=
 ⟨!![u.val,0;0,(u⁻¹).val],by simp [qb]⟩
def M (h2:(2:A)=0) (q:A):V A :=
 ⟨!![q,1;1,0],by simp [qb,jc h2]⟩
@[simp] lemma vC (h2:(2:A)=0) (x:A):E (U h2 x)=!![1,x;0,1]:=rfl
@[simp] lemma kK (h2:(2:A)=0) (x:A):E (L h2 x)=!![1,0;x,1]:=rfl
@[simp] lemma kC (h2:(2:A)=0):E (S h2)=!![0,1;1,0]:=rfl
@[simp] lemma kL (u:Aˣ):E (D u)=!![u.val,0;0,(u⁻¹).val]:=rfl
@[simp] lemma kR (h2:(2:A)=0) (q:A):E (M h2 q)=!![q,1;1,0]:=rfl
lemma jM (h2:(2:A)=0) (x y:A):U h2 x*U h2 y=U h2 (x+y) :=
 zn (by simp [qU])
  (by simp [qU,Qs])
  (by simp [qU])
  (by simp [qU])
lemma z9 (h2:(2:A)=0):U h2 0=1 :=
 zn (by simp) (by simp) (by simp) (by simp)
lemma vk (h2:(2:A)=0) (x:A):(U h2 x)⁻¹=U h2 x :=
 (eq_inv_of_mul_eq_one_left (by rw [jM,zc h2,z9])).symm
lemma kA (h2:(2:A)=0) (x y:A):L h2 x*L h2 y=L h2 (x+y) :=
 zn (by simp [qU])
  (by simp [qU])
  (by simp [qU])
  (by simp [qU])
lemma kw (h2:(2:A)=0):L h2 0=1 :=
 zn (by simp) (by simp) (by simp) (by simp)
lemma kM (h2:(2:A)=0) (x:A):(L h2 x)⁻¹=L h2 x :=
 (eq_inv_of_mul_eq_one_left (by rw [kA,zc h2,kw])).symm
lemma v8 (h2:(2:A)=0):S h2*S h2=1 :=
 zn (by simp [qU])
  (by simp [qU])
  (by simp [qU])
  (by simp [qU])
lemma v0 (h2:(2:A)=0):(S h2)⁻¹=S h2 :=
 (eq_inv_of_mul_eq_one_left (v8 h2)).symm
lemma vQ (h2:(2:A)=0) (x:A):S h2*U h2 x*S h2=L h2 x :=
 zn (by simp [qU])
  (by simp [qU])
  (by simp [qU])
  (by simp [qU])
lemma kN (h2:(2:A)=0) (x:A):S h2*L h2 x*S h2=U h2 x :=
 zn (by simp [qU])
  (by simp [qU])
  (by simp [qU])
  (by simp [qU])
lemma kB (u v:Aˣ):D u*D v=D (u*v) :=
 zn (by simp [qU])
  (by simp [qU])
  (by simp [qU])
  (by simp [qU,Qq])
lemma kO:D (1:Aˣ)=1 :=
 zn (by simp) (by simp) (by simp) (by simp)
lemma kb (u:Aˣ):(D u)⁻¹=D u⁻¹ :=
 (eq_inv_of_mul_eq_one_left (by rw [kB,qO,kO])).symm
lemma kc (h2:(2:A)=0) (u:Aˣ) (x:A) : D u*U h2 x*(D u)⁻¹=U h2 (u.val^2*x):=by
 rw [kb]
 exact zn (by simp [qU])
  (by simp [qU];ring)
  (by simp [qU])
  (by simp [qU])
lemma kd (h2:(2:A)=0) (u:Aˣ) (x:A) : D u*L h2 x*(D u)⁻¹=L h2 ((u⁻¹).val^2*x):=by
 rw [kb]
 exact zn (by simp [qU])
  (by simp [qU])
  (by simp [qU];ring)
  (by simp [qU])
lemma kj (h2:(2:A)=0) (u:Aˣ) : D u=U h2 u.val*L h2 (u⁻¹).val*U h2 u.val*S h2 :=
 zn
  (by simp [qU,Units.mul_inv,zc h2])
  (by simp [qU,Units.mul_inv,zc h2])
  (by simp [qU,Units.inv_mul,zc h2])
  (by simp [qU])
lemma vR (h2:(2:A)=0) (x:A):M h2 x=U h2 x*S h2 :=
 zn (by simp [qU])
  (by simp [qU])
  (by simp [qU])
  (by simp [qU])
lemma kx (h2:(2:A)=0):U h2 1*L h2 1*U h2 1=S h2 :=
 zn (by simp [qU,zc h2])
  (by simp [qU,zc h2])
  (by simp [qU])
  (by simp [qU,zc h2])
lemma zu (h2:(2:A)=0) (g:V A) : E g⁻¹=!![E g 1 1,E g 0 1;E g 1 0,E g 0 0]:=by
 have hd:=zx h2 g
 let gi:V A:=⟨!![E g 1 1,E g 0 1;E g 1 0,E g 0 0],by
  simp [qb,jd h2];rw [Qq (E g 1 1),hd]⟩
 have h7:E gi=!![E g 1 1,E g 0 1;E g 1 0,E g 0 0]:=rfl
 have h8:gi*g=1:=zn
  (by simp only [zE,jV,h7,qU,sum_univ_two]
      simp [Qq (E g 1 1),hd])
  (by simp only [zE,jV,h7,qU,sum_univ_two]
      simp [Qq (E g 1 1),zc h2])
  (by simp only [zE,jV,h7,qU,sum_univ_two]
      simp [Qq (E g 1 0),zc h2])
  (by simp only [zE,jV,h7,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,qX]
      rw [Qq (E g 1 0),Qs,hd])
 exact congrArg E (eq_inv_of_mul_eq_one_left h8).symm
lemma jp {B:Type*} [CommRing B] (f:A →+* B) (h2:(2:A)=0) (x:A) : sM f (U h2 x)=U (jm f h2) (f x) :=
 zn (by simp) (by simp) (by simp) (by simp)
lemma jz {B:Type*} [CommRing B] (f:A →+* B) (h2:(2:A)=0) : sM f (S h2)=S (jm f h2) :=
 zn (by simp) (by simp) (by simp) (by simp)
lemma kD {B:Type*} [CommRing B] (f:A →+* B) (h2:(2:A)=0) (x:A) : sM f (L h2 x)=L (jm f h2) (f x) :=
 zn (by simp) (by simp) (by simp) (by simp)
lemma kk {B:Type*} [CommRing B] (f:A →+* B) (u:Aˣ) : sM f (D u)=D (Units.map f.toMonoidHom u) :=
 zn (by simp) (by simp) (by simp) (by simp)
lemma ju {F:Type*} [Field F] (h2:(2:F)=0) (K:Subgroup (V F)) (hU:∀ x:F,U h2 x∈K) (hS:S h2∈K):K=⊤:=by
 rw [eq_top_iff];intro g _
 have hL:∀ x:F,L h2 x∈K:=fun x => by rw [<- vQ h2 x];exact K.mul_mem (K.mul_mem hS (hU x)) hS
 have hD:∀ u:Fˣ,D u∈K:=fun u => by rw [kj h2 u];exact K.mul_mem (K.mul_mem (K.mul_mem (hU _) (hL _)) (hU _)) hS
 by_cases hc:E g 1 0=0
 · have hd:E g 0 0*E g 1 1=1:=by simpa [hc] using zx h2 g
   let u:Fˣ:=⟨E g 0 0,E g 1 1,hd,Qq (E g 1 1) (E g 0 0) ▸ hd⟩
   have hg:g=U h2 (E g 0 1*E g 0 0)*D u:=zn
     (by simp [u,qU])
     (by simp [u,qU]
         calc E g 0 1=E g 0 1*(E g 0 0*E g 1 1):=by rw [hd,Qx]
           _ = E g 0 1*E g 0 0*E g 1 1:=(Qp _ _ _).symm)
     (by simp [u,hc,qU])
     (by simp [u,qU])
   rw [hg];exact K.mul_mem (hU _) (hD u)
 · let c:Fˣ:=mk0 (E g 1 0) hc;have hd:=zx h2 g
   have hg:g=U h2 (E g 0 0*(c⁻¹).val)*S h2*D c*U h2 (E g 1 1*(c⁻¹).val) :=zn
       (by simp [c,qU,Qp,inv_mul_cancel₀ hc])
       (by simp [c,qU]
           have h0:E g 0 0*(E g 1 0)⁻¹*E g 1 0=E g 0 0:=by rw [Qp,inv_mul_cancel₀ hc,Qx]
           rw [h0]
           calc E g 0 1=E g 0 1*E g 1 0*(E g 1 0)⁻¹:=by
                 rw [Qp,mul_inv_cancel₀ hc,Qx]
             _ = (1+E g 0 0*E g 1 1)*(E g 1 0)⁻¹:=by
                 congr 1
                 calc E g 0 1*E g 1 0
                     = (E g 0 0*E g 1 1+E g 0 1*E g 1 0)+E g 0 0*E g 1 1:=by rw [Qs (E g 0 0*E g 1 1),Qr,zc h2,Qt]
                   _ = 1+E g 0 0*E g 1 1:=by rw [hd]
             _ = E g 0 0*(E g 1 1*(E g 1 0)⁻¹)+(E g 1 0)⁻¹:=by ring)
       (by simp [c,qU])
       (by simp [c,qU]
           rw [Qq (E g 1 1),<- Qp,mul_inv_cancel₀ hc,Qy])
   rw [hg];exact K.mul_mem (K.mul_mem (K.mul_mem (hU _) hS) (hD c)) (hU _)
lemma zK {F:Type*} [Field F] (h2:(2:F)=0) {x:F} (hx:x^2=1) : x=1:=by
 have h0:=QI (show (x+1)^2=0 by rw [zr h2,one_pow,hx,zc h2])
 have h1:=zc h2 1;linear_combination h0-h1
lemma zU {F:Type*} [Field F] [Fintype F] (h2:(2:F)=0) (hcard:4<=Fintype.card F) (N:Subgroup (V F)) (hnorm:N.Normal) (hne:N≠⊥) : N=⊤:=by
 let U2:=U h2;let S2:=S h2
 have h8:Surjective (fun x:F => x^2):=fI.mp fun x y hxy => by linear_combination QI (show (x+y)^2=0 by rw [zr h2,hxy,zc h2])-zc h2 y
 have yc:∀ y:F,y≠0->U2 y∈N->N=⊤:=fun y hy yf => by
  have h9:∀ x:F,U2 x∈N:=fun x => by
   by_cases hx:x=0;· subst hx;simp [U2,z9]
   obtain ⟨u,hu⟩:=h8 (x*y⁻¹);dsimp at hu;have yh:u≠0:=by rintro rfl;simp [hx,hy] at hu
   have yg:=hnorm.conj_mem (U2 y) yf (D (mk0 u yh))
   rwa [kc,show (mk0 u yh).val^2*y=x by change u^2*y=x;rw [hu,Qp,inv_mul_cancel₀ hy,Qx]] at yg
  exact ju h2 N h9 (by rw [<- kx h2];exact N.mul_mem (N.mul_mem (h9 1) (by rw [<- vQ h2 1];simpa [U2,S2,v0 h2] using hnorm.conj_mem (U2 1) (h9 1) S2)) (h9 1))
 obtain ⟨u0,yh,yz⟩:∃ u:F,u≠0/\u≠1:=by by_contra h;push Not at h;have :Fintype.card F<=2:=(Finset.card_le_card (s:=univ) (t:=({0,1}:Finset F)) fun x _ => by by_cases hx:x=0 <;> simp [hx,h]).trans Finset.card_le_two;omega
 have ye:∀ g∈N,g≠1->E g 1 0=0->∃ y:F,y≠0/\U2 y∈N:=fun g hg ys hc => by
  have hd:E g 0 0*E g 1 1=1:=by simpa [hc] using zx h2 g
  by_cases ha:E g 0 0=1
  · have yt:E g 1 1=1:=by simpa [ha] using hd
    exact ⟨E g 0 1,fun hb0 => ys (zn ha hb0 hc yt),by rwa [show U2 (E g 0 1)=g from zn ha.symm rfl hc.symm yt.symm]⟩
  · have yq:g*(U2 1*g⁻¹*(U2 1)⁻¹)=U2 (E g 0 0^2+1):=by
     rw [vk];refine zn (by simp [U2,zu h2 g,qU,hc,hd]) (by
      simp only [U2,zE,vC,zu h2 g,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,hc,Qv,Qw,Qx,Qy,Qt,Qu]
      calc E g 0 0*(E g 1 1+(E g 0 1+E g 0 0))+E g 0 1*E g 0 0
          = E g 0 0*E g 1 1+(E g 0 0*E g 0 1+E g 0 0*E g 0 1)+E g 0 0^2:=by ring
        _ = E g 0 0^2+1:=by rw [hd,zc h2,Qt,Qs]) (by simp [U2,zu h2 g,qU,hc]) (by simp [U2,zu h2 g,qU,hc,Qq,hd])
    exact ⟨E g 0 0^2+1,fun hz => ha (zK h2 (by linear_combination hz-zc h2 1)),yq ▸ N.mul_mem hg (hnorm.conj_mem g⁻¹ (N.inv_mem hg) (U2 1))⟩
 obtain ⟨g,hg,ys⟩:∃ g∈N,g≠1:=by by_contra h;push Not at h;exact hne (le_antisymm (fun g hg => h g hg) bot_le)
 by_cases hc:E g 1 0=0
 · obtain ⟨y,hy,yf⟩:=ye g hg ys hc;exact yc y hy yf
 · let g1:=U2 (E g 0 0*(E g 1 0)⁻¹)*g*(U2 (E g 0 0*(E g 1 0)⁻¹))⁻¹;have yy:g1∈N:=hnorm.conj_mem g hg _
   obtain ⟨c0,yi⟩:=h8 (E g 1 0);dsimp at yi;have h7:c0≠0:=by rintro rfl;simp at yi;exact hc yi.symm
   let g2:=D (mk0 c0 h7)*g1*(D (mk0 c0 h7))⁻¹;have yu:g2∈N:=hnorm.conj_mem g1 yy _
   have yj:E g1 0 0=0:=by simp [g1,U2,vk,qU,Qp,inv_mul_cancel₀ hc,zc h2]
   have yk:E g1 1 0=E g 1 0:=by simp only [g1,U2,vk,zE,vC,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one];simp
   have ya:E g2 0 0=0:=by simp only [g2,kb,zE,kL,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,yj];simp
   have yb:E g2 1 0=1:=by
    simp only [g2,kb,zE,kL,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,yk,Units.val_mk0,Units.val_inv_eq_inv_val,Qw,Qv,Qt,Qu]
    calc c0⁻¹*E g 1 0*c0⁻¹=c0⁻¹*c0^2*c0⁻¹:=by rw [<- yi]
     _ = (c0⁻¹*c0)*(c0*c0⁻¹):=by ring
     _ = 1:=by rw [inv_mul_cancel₀ h7,mul_inv_cancel₀ h7,Qx]
   have yd:E g2 0 1=1:=by simpa [ya,yb] using zx h2 g2
   let w:=g2*(D (mk0 u0 yh)*g2⁻¹*(D (mk0 u0 yh))⁻¹);let w':=S2*w*(S2)⁻¹;have hw':w'∈N:=hnorm.conj_mem w (N.mul_mem yu (hnorm.conj_mem g2⁻¹ (N.inv_mem yu) _)) _
   have ym:E w' 1 0=0:=by simp only [w',w,S2,v0 h2,kb,zE,kC,kL,zu h2 g2,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,ya,yd,yb,Units.val_mk0,Units.val_inv_eq_inv_val];simp
   have yl:E w' 0 0=u0^2:=by simp only [w',w,S2,v0 h2,kb,zE,kC,kL,zu h2 g2,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,ya,yd,yb,Units.val_mk0,Units.val_inv_eq_inv_val];simp;ring
   obtain ⟨y,hy,yf⟩:=ye w' hw' (fun he => yz (zK h2 (by rw [<- yl,he];simp))) ym;exact yc y hy yf
end ElemMat
noncomputable def H (m:P2):Subgroup (V (R m)) :=closure {U (za m) 1,U (za m) (mk m X),U (za m) (mk m (X^2)),S (za m)}
lemma jH (m:P2):U (za m) 1∈H m :=
 subset_closure (by simp)
lemma vd (m:P2):U (za m) (mk m X)∈H m :=
 subset_closure (by simp)
lemma kl (m:P2):U (za m) (mk m (X^2))∈H m :=
 subset_closure (by simp)
lemma je (m:P2):S (za m)∈H m :=
 subset_closure (by simp)
lemma zy (c:ZMod 2):c=0\/c=1:=by
 fin_cases c
 · left;rfl
 · right;rfl
lemma zO (m q:P2) (hq:q.natDegree<=2) : U (za m) (mk m q)∈H m:=by
 have h7:∀ a b:R m,U (za m) a∈H m->U (za m) b∈H m ->
  U (za m) (a+b)∈H m:=fun a b ha hb => by
  rw [<- jM];exact (H m).mul_mem ha hb
 have hc:∀ c:ZMod 2,∀ a:R m,U (za m) a∈H m ->
  U (za m) (mk m (C c)*a)∈H m:=fun c a ha => by
  rcases zy c with rfl | rfl
  · simp only [QC,Qw,z9];exact (H m).one_mem
  · simpa using ha
 have h8:q=C (q.coeff 0)+C (q.coeff 1)*X+C (q.coeff 2)*X^2:=by
  ext n;simp only [KC,coeff_C,coeff_C_mul_X,KE]
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | n+3 =>
   simp [qp (show q.natDegree < n+3 by omega)]
 rw [h8,Qz,Qz,QA,QA]
 exact h7 _ _ (h7 _ _ (by simpa using hc (q.coeff 0) 1 (jH m))
  (hc (q.coeff 1) (mk m X) (vd m)))
  (hc (q.coeff 2) (mk m (X^2)) (kl m))
lemma jW (m q:P2) (hq:q.natDegree<=2) : L (za m) (mk m q)∈H m:=by rw [<- vQ (za m)];exact (H m).mul_mem ((H m).mul_mem (je m) (zO m q hq)) (je m)
noncomputable def zb {m1 m2:P2} (hd:m1∣m2):R m2 →+* R m1 :=Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hd)
@[simp] lemma zf {m1 m2:P2} (hd:m1∣m2) (x:P2) : zb hd (mk m2 x)=mk m1 x :=Ideal.Quotient.factor_mk _ x
lemma zI {m1 m2:P2} (hd:m1∣m2) : (H m2).map (sM (zb hd))=H m1:=by
 have h1:∀ x:P2,sM (zb hd) (U (za m2) (mk m2 x)) =
  U (za m1) (mk m1 x):=fun x => by
  rw [jp,zf]
 have h2:sM (zb hd) (S (za m2)) =S (za m1):=jz _ _;unfold H;rw [MonoidHom.map_closure];congr 1;ext g;simp only [Set.mem_image,Set.mem_insert_iff,Set.mem_singleton_iff];constructor
 · rintro ⟨a,rfl | rfl | rfl | rfl,rfl⟩
   · left;simpa using h1 1
   · right;left;exact h1 X
   · right;right;left;exact h1 (X^2)
   · right;right;right;exact h2
 · rintro (rfl | rfl | rfl | rfl)
   · exact ⟨_,Or.inl rfl,by simpa using h1 1⟩
   · exact ⟨_,Or.inr (Or.inl rfl),h1 X⟩
   · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),h1 (X^2)⟩
   · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),h2⟩
noncomputable def jN (m:P2):List P2->V (R m)
 | [] => 1
 | q :: l => M (za m) (mk m q)*jN m l
lemma kE (m:P2) (w:List P2) (u v:P2) : E (jN m w) *ᵥ ![mk m u,mk m v]=![mk m (primWalk m w (u,v)).1,mk m (primWalk m w (u,v)).2]:=by
 induction w with
 | nil => simp [jN,primWalk]
 | cons q l ih =>
  simp only [jN,primWalk,primStep,zE];rw [<- Matrix.mulVec_mulVec,ih]
  ext i;fin_cases i <;>
   simp [Matrix.mulVec,dotProduct,z8]
lemma vh {m:P2} (hm:m.Monic):Finite (V (R m)):=by have : Finite (R m):=ji hm;exact Finite.of_injective E Subtype.val_injective
lemma jj {G:Type*} [Group G] [Finite G]
 {T:Set G} {g:G} (hg:g∈closure T):g∈Submonoid.closure T:=by
 let K:Subgroup G :=
  { carrier:=(Submonoid.closure T:Set G)
    mul_mem':=Submonoid.mul_mem _
    one_mem':=Submonoid.one_mem _
    inv_mem':=fun {x} hx => by
      have h7:0 < orderOf x:=IsOfFinOrder.orderOf_pos (isOfFinOrder_of_finite x)
      have : x⁻¹=x^(orderOf x-1):=by
        symm;refine eq_inv_of_mul_eq_one_left ?_
        rw [<- Kf,Kz h7,pow_orderOf_eq_one]
      rw [this];exact Submonoid.pow_mem _ hx _}
 exact (Subgroup.closure_le K).mpr (fun _ hx => Submonoid.subset_closure hx) hg
lemma kg (m:P2) : H m<=closure {g:V (R m) | ∃ q:P2,(q.natDegree=1\/q.natDegree=2)/\M (za m) (mk m q)=g}:=by
 set G:=closure {g:V (R m) |
  ∃ q:P2,(q.natDegree=1\/q.natDegree=2)/\M (za m) (mk m q)=g}
 have hM:∀ q:P2,q.natDegree=1\/q.natDegree=2 ->M (za m) (mk m q)∈G:=fun q hq =>
  subset_closure ⟨q,hq,rfl⟩
 have h7:∀ a b:P2,(a.natDegree=1\/a.natDegree=2) ->(b.natDegree=1\/b.natDegree=2)->U (za m) (mk m (a+b))∈G :=
  fun a b ha hb => by
   have : M (za m) (mk m a)*(M (za m) (mk m b))⁻¹ =
    U (za m) (mk m (a+b)):=by
    rw [vR,vR,_root_.mul_inv_rev,v0,vk,Qp,<- Qp (S _),v8,Qy,jM,Qz]
   rw [<- this];exact G.mul_mem (hM a ha) (G.inv_mem (hM b hb))
 have hU1:U (za m) 1∈G:=by
  have h:=h7 (X+1) X (Or.inl (by compute_degree!)) (Or.inl QO)
  have h8:(X+1:P2)+X=1:=by
   calc (X+1:P2)+X=(X+X)+1:=by ring
     _ = 1:=by rw [zc jU,Qu]
  simpa [h8] using h
 have h9:U (za m) (mk m X)∈G:=by
  have h:=h7 (X^2+X) (X^2)
   (Or.inr (by compute_degree!)) (Or.inr (by compute_degree!))
  have h8:(X^2+X:P2)+X^2=X:=by
   calc (X^2+X:P2)+X^2=(X^2+X^2)+X:=by ring
     _ = X:=by rw [zc jU,Qu]
  simpa [h8] using h
 have hS:S (za m)∈G:=by
  have : U (za m) (mk m X)*M (za m) (mk m X)=S (za m):=by rw [vR,<- Qp,jM,zc (za m),z9,Qy]
  rw [<- this];exact G.mul_mem h9 (hM X (Or.inl QO))
 have hUX2:U (za m) (mk m (X^2))∈G:=by
  have : M (za m) (mk m (X^2))*S (za m) =
   U (za m) (mk m (X^2)):=by
   rw [vR,Qp,v8,Qx]
  rw [<- this];exact G.mul_mem (hM (X^2) (Or.inr (by compute_degree!))) hS
 refine (Subgroup.closure_le G).mpr ?_
 rintro g (rfl | rfl | rfl | rfl) <;> assumption
lemma vt {m:P2} (hm:m.Monic) {g:V (R m)} (hg:g∈H m) : ∃ w:List P2,(∀ q∈w,q.natDegree=1\/q.natDegree=2)/\jN m w=g:=by
 have : Finite (V (R m)):=vh hm;have h9:=jj (kg m hg)
 have h8:∀ x∈Submonoid.closure {g:V (R m) |
  ∃ q:P2,(q.natDegree=1\/q.natDegree=2)/\M (za m) (mk m q)=g},
  ∃ w:List P2,(∀ q∈w,q.natDegree=1\/q.natDegree=2)/\jN m w=x:=by
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
   rcases hx with ⟨q,hq,rfl⟩
   exact ⟨[q],by simp [hq],by simp [jN]⟩
  | one => exact ⟨[],by simp,rfl⟩
  | mul _ _ _ _ ihx ihy =>
   obtain ⟨wx,ya,rfl⟩:=ihx;obtain ⟨wy,yb,rfl⟩:=ihy
   refine ⟨wx ++ wy,fun q hq => by
    rcases List.mem_append.mp hq with h | h;exact ya q h;exact yb q h,?_⟩
   have h7:∀ l1 l2:List P2,jN m (l1 ++ l2)=jN m l1*jN m l2:=by
    intro l1 l2;induction l1 with
    | nil => simp [jN]
    | cons a l ihl => change jN m (a :: (l ++ l2))=_;rw [jN,jN,ihl,Qp]
   exact h7 wx wy
 exact h8 g h9
lemma j5 {m p q:P2} (hpq:(p,q)∈PrimSet m) : ∃ x y:R m,x*mk m p+y*mk m q=1:=by
 have h8:=(qB.mp hpq).2;set g1:=EuclideanDomain.gcd p q;set g2:=EuclideanDomain.gcd g1 m
 have hu:IsUnit g2:=h8 g2
  ((eL g1 m).trans (eL p q))
  ((eL g1 m).trans (EuclideanDomain.gcd_dvd_right p q))
  (EuclideanDomain.gcd_dvd_right g1 m)
 obtain ⟨u,ya⟩:=hu;have h1:=EuclideanDomain.gcd_eq_gcd_ab p q;have h2:=EuclideanDomain.gcd_eq_gcd_ab g1 m
 have h7:(u⁻¹ : P2ˣ).val *(gcdA g1 m*(p*gcdA p q+q*eB p q) +
  m*eB g1 m)=1:=by
  rw [<- h1,Qq (gcdA g1 m) g1,<- h2];change (u⁻¹ : P2ˣ).val*g2=1;rw [<- ya];exact Units.inv_mul u
 refine ⟨mk m ((u⁻¹ : P2ˣ).val*gcdA g1 m*gcdA p q),mk m ((u⁻¹ : P2ˣ).val*gcdA g1 m*eB p q),?_⟩
 have h9:=congrArg (mk m) h7;simp only [QA,Qz,QB,zh.mpr (KK m),Qw,Qt] at h9
 calc mk m ((u⁻¹ : P2ˣ).val*gcdA g1 m*gcdA p q)*mk m p +
      mk m ((u⁻¹ : P2ˣ).val*gcdA g1 m*eB p q)*mk m q
     = mk m (u⁻¹ : P2ˣ).val*(mk m (gcdA g1 m) *
         (mk m p*mk m (gcdA p q)+mk m q*mk m (eB p q))):=by
       simp only [QA];ring
   _ = 1:=h9
lemma jx {n:ℕ} {p:P2} (h:p=0\/p.natDegree < n) : p∈polysLt n:=by
 unfold polysLt;refine K7.mpr ⟨fun i => p.coeff (n-1-i.val),qd _,?_⟩;ext j;simp only [polyOfTheta,finsetSum_coeff,KE]
 by_cases hj:j < n
 · rw [qP ⟨n-1-j,by omega⟩ (fun i _ hi => by
     have hv:=i.isLt;rw [if_neg (show j≠n-1-i.val from fun he => hi (Fin.ext (by dsimp;omega)))])
     (fun h' => absurd (qd _) h')]
   have h7:n-1-(n-1-j)=j:=by omega
   simp [h7]
 · rw [K5 fun i _ => by have hv:=i.isLt;simp [show j≠n-1-i.val by omega]]
   rcases h with rfl | hlt
   · simp
   · exact (qp (lt_of_lt_of_le hlt (Nat.le_of_not_lt hj))).symm
lemma jv {m a b:P2} (hm:m.Monic) (hab:mk m a=mk m b) : a %ₘ m=b %ₘ m:=by
 obtain ⟨q,hq⟩:=zA.mp hab
 have ha:b %ₘ m+m*(b /ₘ m+q)=a:=by
  have hb:=qF b m
  calc b %ₘ m+m*(b /ₘ m+q)=(b %ₘ m+m*(b /ₘ m))+m*q:=by ring
    _ = b+(a-b):=by rw [hb,<- hq]
    _ = a:=by ring
 exact (div_modByMonic_unique (b /ₘ m+q) (b %ₘ m) hm ⟨ha,qQ b hm⟩).2
lemma vD {m:P2} (hm:m.Monic) {u v:P2×P2} (hu:u∈PrimSet m) (hv:v∈PrimSet m) (h1:mk m u.1=mk m v.1) (h2:mk m u.2=mk m v.2):u=v:=by
 have h7:∀ p:P2,p∈polysLt m.natDegree->p %ₘ m=p:=fun p hp => by
  obtain ⟨θ,_,rfl⟩:=K7.mp hp;refine (modByMonic_eq_self_iff hm).mpr ?_
  by_cases h0:polyOfTheta m.natDegree θ=0
  · rw [h0,degree_zero,qD hm.ne_zero];exact bot_lt_coe _
  · rw [qD h0,qD hm.ne_zero];refine qj.mpr ?_
    have h8:∀ j,m.natDegree<=j->(polyOfTheta m.natDegree θ).coeff j=0:=fun j hj => by
      simp only [polyOfTheta,finsetSum_coeff,KE]
      exact K5 fun i _ => by have :=i.isLt;simp [show j≠m.natDegree-1-i.val by omega]
    by_contra hge;push Not at hge
    exact QK.mpr h0 (h8 _ hge)
 refine pE ?_ ?_
 · rw [<- h7 u.1 (qG.mp (qB.mp hu).1).1,
       <- h7 v.1 (qG.mp (qB.mp hv).1).1]
   exact jv hm h1
 · rw [<- h7 u.2 (qG.mp (qB.mp hu).1).2,
       <- h7 v.2 (qG.mp (qB.mp hv).1).2]
   exact jv hm h2
lemma vu {m:P2} (hm:m.Monic) (htrans:∀ v:Fin 2->R m,(∃ x y:R m,x*v 0+y*v 1=1)->∃ g∈H m,E g *ᵥ ![1,0]=v) : ∀ u∈PrimSet m,∀ v∈PrimSet m,∃ w:List P2,(∀ q∈w,q.natDegree=1\/q.natDegree=2)/\primWalk m w u=v:=by
 intro u hu v hv;obtain ⟨gu,yi,h9⟩:=htrans ![mk m u.1,mk m u.2] (j5 hu);obtain ⟨gv,yj,ya⟩:=htrans ![mk m v.1,mk m v.2] (j5 hv);obtain ⟨w,hw,yf⟩:=vt hm ((H m).mul_mem yj ((H m).inv_mem yi));refine ⟨w,hw,?_⟩
 have h7:primWalk m w u∈PrimSet m:=by
  have ye:∀ q:P2,∀ p∈PrimSet m,primStep m q p∈PrimSet m:=fun q p hp => by
   have yd:=(qB.mp hp).2;refine qB.mpr ⟨qG.mpr ⟨?_,?_⟩,fun d hd1 hd2 hdm => ?_⟩
   · refine jx ?_
     by_cases h0:(q*p.1+p.2) %ₘ m=0;· left;exact h0
     · right;have h8:=qQ (q*p.1+p.2) hm
       rw [qD h0,qD hm.ne_zero] at h8;exact qj.mp h8
   · refine jx ?_
     by_cases h0:p.1 %ₘ m=0;· left;exact h0
     · right;have h8:=qQ p.1 hm
       rw [qD h0,qD hm.ne_zero] at h8;exact qj.mp h8
   · have yb:d∣p.1:=by
       have he:=qF p.1 m;rw [<- he];exact dvd_add hd2 (hdm.trans (KJ m _))
     have yg:d∣p.2:=by
       have he:=qF (q*p.1+p.2) m
       have yh:d∣q*p.1+p.2:=by rw [<- he];exact dvd_add hd1 (hdm.trans (KJ m _))
       exact (dvd_add_right (yb.trans (KI p.1 q))).mp yh
     exact yd d yb yg hdm
  clear hw yf
  induction w with
  | nil => exact hu
  | cons q l ih => exact ye q _ ih
 have yc:![mk m (primWalk m w u).1,mk m (primWalk m w u).2]=![mk m v.1,mk m v.2]:=by rw [<- kE m w u.1 u.2,yf,<- h9,Matrix.mulVec_mulVec,<- zE,inv_mul_cancel_right,ya]
 exact vD hm h7 hv (congrFun yc 0) (congrFun yc 1)
def zY {G:Type*} [Group G] (s:G) (K:Subgroup G):Subgroup G :=
 {carrier:={x | s⁻¹*x*s∈K}
  one_mem':=by simp
  mul_mem':=fun {a b} ha hb => by
   change s⁻¹*(a*b)*s∈K
   have : s⁻¹*(a*b)*s=(s⁻¹*a*s)*(s⁻¹*b*s):=by simp [Qp]
   rw [this];exact K.mul_mem ha hb
  inv_mem':=fun {a} ha => by
   change s⁻¹*a⁻¹*s∈K
   have : s⁻¹*a⁻¹*s=(s⁻¹*a*s)⁻¹:=by simp [Qp]
   rw [this];exact K.inv_mem ha}
def jP {G:Type*} [Group G] (K:Subgroup G):Subgroup G :=
 {carrier:={n | ∀ x,n*x*n⁻¹∈K↔x∈K}
  one_mem':=fun x => by simp
  mul_mem':=fun {a b} ha hb x => by
   calc (a*b)*x*(a*b)⁻¹∈K↔a*(b*x*b⁻¹)*a⁻¹∈K:=by
         simp [Qp]
     _ ↔ b*x*b⁻¹∈K:=ha _
     _ ↔ x∈K:=hb _
  inv_mem':=fun {a} ha x => by
   rw [inv_inv]
   calc a⁻¹*x*a∈K↔a*(a⁻¹*x*a)*a⁻¹∈K:=(ha _).symm
     _ ↔ x∈K:=by simp [Qp]}
lemma ky {G:Type*} [Group G] (K:Subgroup G):K<=jP K:=fun n hn x =>
 ⟨fun h => by
  have : x=n⁻¹*(n*x*n⁻¹)*n:=by simp [Qp]
  rw [this];exact K.mul_mem (K.mul_mem (K.inv_mem hn) h) hn,fun h => K.mul_mem (K.mul_mem hn h) (K.inv_mem hn)⟩
lemma jX {α : Type*} [Fintype α] [DecidableEq α] (a:α) : Fintype.card {x:α // x≠a}+1=Fintype.card α:=by
 let e:{x:α // x≠a} ⊕ Unit≃α :=
  { toFun:=fun s => match s with | Sum.inl x => x.1 | Sum.inr () => a
    invFun:=fun x => if h:x=a then Sum.inr () else Sum.inl ⟨x,h⟩
    left_inv:=fun s => by
      cases s with
      | inl x => dsimp;simp [x.2]
      | inr u => cases u;dsimp;simp
    right_inv:=fun x => by
      dsimp;by_cases h:x=a
      · simp [h]
      · simp [h]}
 simpa using qx e
lemma ve {Γ X:Type*} [Group Γ] [Fintype Γ] [Fintype X] [MulAction Γ X] (hfree:∀ (g:Γ) (x:X),g•x=x->g=1) : Fintype.card Γ∣Fintype.card X:=by
 let : Setoid X:=MulAction.orbitRel Γ X;let Q:=Quotient (MulAction.orbitRel Γ X);let : Fintype Q:=oF Q
 let e:Γ×Q≃X:=Equiv.ofBijective (fun p => p.1•p.2.out)
  ⟨fun ⟨g,q⟩ ⟨h,r⟩ heq => by
   dsimp at heq
   have h7:q=r:=by
    rw [<- out_eq q,<- out_eq r]
    exact Quotient.sound ⟨g⁻¹*h,by
     change (g⁻¹*h)•r.out=q.out;rw [mul_smul,<- heq,inv_smul_smul]⟩
   subst h7
   have : (h⁻¹*g)•q.out=q.out:=by rw [mul_smul,heq,inv_smul_smul]
   exact pE (eq_of_inv_mul_eq_one (hfree _ _ this)).symm rfl,
   fun x => by
    let q:Q:=qM _ x;obtain ⟨g,hg⟩:=Quotient.exact (out_eq q)
    exact ⟨(g⁻¹,q),by
     change g⁻¹•q.out=x;change g•x=q.out at hg;rw [<- hg,inv_smul_smul]⟩⟩
 refine ⟨Fintype.card Q,?_⟩
 simpa [Fintype.card_prod] using (qx e).symm
lemma z7 {A:Type*} [CommRing A] (g h:V A) : E (h*g*h⁻¹) 0 0+E (h*g*h⁻¹) 1 1=E g 0 0+E g 1 1:=by
 have h7:∀ x y:kI A,
  (x*y) 0 0+(x*y) 1 1=(y*x) 0 0+(y*x) 1 1:=fun x y => by
  simp [qU];ring
 calc (E h*E g*E h⁻¹) 0 0+(E h*E g*E h⁻¹) 1 1
     = (E h⁻¹*(E h*E g)) 0 0+(E h⁻¹*(E h*E g)) 1 1:=h7 _ _
   _ = (E (h⁻¹*h)*E g) 0 0+(E (h⁻¹*h)*E g) 1 1:=by rw [<- Matrix.mul_assoc];rfl
   _ = E g 0 0+E g 1 1:=by rw [qO,jV,Qf]
lemma vf {A:Type*} [CommRing A] (h2:(2:A)=0) (g:V A) : E (g*g)=1+(E g 0 0+E g 1 1)•E g:=by
 have hd:=zx h2 g
 ext i j;fin_cases i <;> fin_cases j <;>
  simp only [zE,qU,sum_univ_two,Matrix.add_apply,qX,Matrix.one_apply_ne',Matrix.smul_apply,smul_eq_mul,Fin.zero_eta,Fin.mk_one,ne_eq,KM,KL,not_false_eq_true]
 · calc E g 0 0*E g 0 0+E g 0 1*E g 1 0
       = (E g 0 0*E g 1 1+E g 0 1*E g 1 0) +(E g 0 0+E g 1 1)*E g 0 0 -
           (E g 0 0*E g 1 1+E g 0 0*E g 1 1):=by ring
     _ = 1+(E g 0 0+E g 1 1)*E g 0 0:=by rw [hd,zc h2,Ko]
 · ring
 · ring
 · calc E g 1 0*E g 0 1+E g 1 1*E g 1 1
       = (E g 0 0*E g 1 1+E g 0 1*E g 1 0) +(E g 0 0+E g 1 1)*E g 1 1 -
           (E g 0 0*E g 1 1+E g 0 0*E g 1 1):=by ring
     _ = 1+(E g 0 0+E g 1 1)*E g 1 1:=by rw [hd,zc h2,Ko]
lemma zN {F:Type*} [Field F] (h2:(2:F)=0) (g:V F) : g*g=1↔E g 0 0+E g 1 1=0:=by
 constructor
 · intro hsq;have h8:=vf h2 g;rw [hsq,jV] at h8
   have h7:(E g 0 0+E g 1 1)•E g=0:=by have :=congrArg (fun X => X-1) h8;simpa [Kn] using this.symm
   by_contra htr
   have ya:E g=0:=by
     ext i j;have h9:=congrFun (congrFun h7 i) j
     simp [smul_eq_mul,htr] at h9;exact h9
   have :=g.2;change (E g).det=1 at this;simp [ya] at this
 · intro htr;exact Y (by change E (g*g)=E 1;rw [vf h2 g,htr,zero_smul,Qt];rfl)
lemma vi {F:Type*} [Field F] (h2:(2:F)=0) {g h:V F} (htr:E g 0 0+E g 1 1≠0) (hcomm:h*g=g*h) : ∃ α β : F,E h=α•1+β•E g:=by
 have he:∀ i j,(E h*E g) i j=(E g*E h) i j:=fun i j =>
  congrFun (congrFun (congrArg E hcomm) i) j
 have h7:=he 0 1;have h8:=he 1 0;simp only [qU,sum_univ_two] at h7 h8;let β:=(E h 0 0+E h 1 1)*(E g 0 0+E g 1 1)⁻¹;let α:=E h 0 0+β*E g 0 0
 have hq:E h 0 1=β*E g 0 1:=by
  have : E h 0 1*(E g 0 0+E g 1 1)=(E h 0 0+E h 1 1)*E g 0 1:=by
   have ha:=zc h2 (E h 0 0*E g 0 1);have hb:=zc h2 (E h 0 1*E g 1 1)
   calc E h 0 1*(E g 0 0+E g 1 1)
       = (E h 0 0*E g 0 1+E h 0 1*E g 1 1) +
           (E h 0 0*E g 0 1+E h 0 1*E g 0 0):=by
         ring_nf;rw [show E h 0 0*E g 0 1*2=0 by rw [h2,Qv]];ring
     _ = (E g 0 0*E h 0 1+E g 0 1*E h 1 1) +
           (E h 0 0*E g 0 1+E h 0 1*E g 0 0):=by rw [h7]
     _ = (E h 0 0+E h 1 1)*E g 0 1 +
           (E h 0 1*E g 0 0+E h 0 1*E g 0 0):=by ring
     _ = (E h 0 0+E h 1 1)*E g 0 1:=by rw [zc h2,Qt]
  calc E h 0 1=E h 0 1*(E g 0 0+E g 1 1)*(E g 0 0+E g 1 1)⁻¹:=by
        rw [Qp,mul_inv_cancel₀ htr,Qx]
    _ = β*E g 0 1:=by rw [this];dsimp [β];ring
 have hr:E h 1 0=β*E g 1 0:=by
  have : E h 1 0*(E g 0 0+E g 1 1)=(E h 0 0+E h 1 1)*E g 1 0:=by
   calc E h 1 0*(E g 0 0+E g 1 1)
       = (E h 1 0*E g 0 0+E h 1 1*E g 1 0) +
           (E h 1 0*E g 1 1+E h 1 1*E g 1 0):=by
         ring_nf;rw [show E h 1 1*E g 1 0*2=0 by rw [h2,Qv]];ring
     _ = (E g 1 0*E h 0 0+E g 1 1*E h 1 0) +
           (E h 1 0*E g 1 1+E h 1 1*E g 1 0):=by rw [h8]
     _ = (E h 0 0+E h 1 1)*E g 1 0 +
           (E h 1 0*E g 1 1+E h 1 0*E g 1 1):=by ring
     _ = (E h 0 0+E h 1 1)*E g 1 0:=by rw [zc h2,Qt]
  calc E h 1 0=E h 1 0*(E g 0 0+E g 1 1)*(E g 0 0+E g 1 1)⁻¹:=by
        rw [Qp,mul_inv_cancel₀ htr,Qx]
    _ = β*E g 1 0:=by rw [this];dsimp [β];ring
 have hp:E h 0 0=α+β*E g 0 0:=by dsimp [α];rw [Qr,zc h2,Qt]
 have hs:E h 1 1=α+β*E g 1 1:=by
  have hβt:β*(E g 0 0+E g 1 1)=E h 0 0+E h 1 1:=by dsimp [β];rw [Qp,inv_mul_cancel₀ htr,Qx]
  dsimp [α]
  calc E h 1 1=(E h 0 0+E h 1 1)+E h 0 0:=by
        rw [Qs (E h 0 0),Qr,zc h2,Qt]
    _ = β*(E g 0 0+E g 1 1)+E h 0 0:=by rw [<- hβt]
    _ = E h 0 0+β*E g 0 0+β*E g 1 1:=by ring
 refine ⟨α,β,?_⟩
 ext i j;fin_cases i <;> fin_cases j <;>
  simp [smul_eq_mul,hp,hq,hr,hs]
lemma vG {F:Type*} [Field F] (h2:(2:F)=0) {h:V F} (hn:h≠1) (α : F):E h≠α•1:=fun he => by
 have h7:α^2=1:=by have :=h.2;change (E h).det=1 at this;rw [he,qb] at this;simpa [sq] using this
 exact hn (Y (by change E h=E 1;rw [he,zK h2 h7,one_smul];rfl))
lemma kh {m k c a2:ℕ} (hk8:8<=k) (_hc3:3<=c) (hm_ge:k+1<=m) (hc_dvd:c∣k-1) (ha2_dvd:a2∣m) (hm_odd:Odd m) (ha2_ge3:3<=a2) (hkey:(m:Z)*(k:Z)*((a2:Z)-(c:Z))=2*(a2:Z)*((m:Z)-1)) : c=k-1:=by
 have h7:m*k*(a2-c)=2*a2*(m-1):=by
  have yc:c<=a2:=by
   by_contra hlt;push Not at hlt
   have hm1:(1:Z) < m:=by exact_mod_cast (by omega:1 < m)
   have ye:(0:Z) < a2:=by positivity
   have yg:(0:Z) < k:=by positivity
   have yq:(a2:Z)-c < 0:=by
    have : (a2:Z) < c:=by exact_mod_cast hlt
    linarith
   have hpos_r:(0:Z) < 2*(a2:Z)*((m:Z)-1):=mul_pos (mul_pos (by norm_num) ye) (by linarith);have hneg_l:(m:Z)*(k:Z)*((a2:Z)-c) < 0 :=mul_neg_of_pos_of_neg (mul_pos (by positivity) yg) yq;linarith
  exact_mod_cast (by
   push_cast;rw [Kv yc,Kv (by omega:1<=m)];exact hkey:((m*k*(a2-c):ℕ):Z)=((2*a2*(m-1):ℕ):Z))
 obtain ⟨t,h8⟩:=ha2_dvd
 have yh:t=1:=by
  have h9:Odd t:=hm_odd.of_dvd_nat ⟨a2,by rw [h8,Qq]⟩
  have ys:a2*(t*k*(a2-c))=a2*(2*(t*a2-1)):=by
   rw [h8] at h7
   calc a2*(t*k*(a2-c))=a2*t*k*(a2-c):=by ring
     _ = 2*a2*(a2*t-1):=h7
     _ = a2*(2*(t*a2-1)):=by ring
  have yo:t*k*(a2-c)=2*(t*a2-1) :=Kw (by omega:0 < a2) ys
  have yd:t∣2:=by
   have yi:t∣2*(t*a2-1):=⟨k*(a2-c),by rw [<- yo];ring⟩
   have h1:2*(t*a2-1)+2=2*t*a2:=by
    have yr:1<=t*a2:=Nat.mul_pos (by rcases h9 with ⟨s,hs⟩;omega) (by omega)
    calc 2*(t*a2-1)+2=2*(t*a2-1+1):=by ring
      _ = 2*(t*a2):=by rw [Kz yr]
      _ = 2*t*a2:=by ring
   have ya:t∣2*t*a2:=⟨2*a2,by ring⟩;rw [<- h1] at ya;exact (Nat.dvd_add_right yi).mp ya
  have ht_le2:t<=2:=Nat.le_of_dvd (by omega) yd
  rcases h9 with ⟨s,hs⟩;omega
 have yj:a2=m:=by rw [h8,yh,Qx]
 rw [yj] at h7
 have yk:k*(m-c)=2*(m-1) :=Kw (by omega:0 < m) (by
  calc m*(k*(m-c))=m*k*(m-c):=by ring
    _ = 2*m*(m-1):=h7
    _ = m*(2*(m-1)):=by ring)
 have yc:c<=k-1:=Nat.le_of_dvd (by omega) hc_dvd;have yf:k*(m-(k-1))<=k*(m-c):=mul_le_mul_left k (by omega);have yl:k*(m-(k-1))<=2*(m-1):=yk ▸ yf
 have hle_z:(k:ℤ)*((m:ℤ)-((k:ℤ)-1))<=2*((m:ℤ)-1):=by
  have ym:((m-(k-1):ℕ):ℤ)=(m:ℤ)-((k:ℤ)-1):=by omega
  have yn:((m-1:ℕ):ℤ)=(m:ℤ)-1:=by omega
  rw [<- ym,<- yn];exact_mod_cast yl
 have hfac:((k:ℤ)-2)*((m:ℤ)-((k:ℤ)+1))<=0:=by nlinarith
 have yb:m=k+1:=by
  by_contra hne
  have : (k:ℤ)+1 < m:=by omega
  have : 0 < ((k:ℤ)-2)*((m:ℤ)-((k:ℤ)+1)):=mul_pos (by omega) (by omega);linarith
 rw [yb] at yk
 have : k*(k+1-c)=2*k:=by simpa using yk
 have : k+1-c=2:=Kw (by omega:0 < k) (by linarith);omega
section IrredDickson
variable {F:Type*} [Field F] [Fintype F]
lemma jn {α : Type*} [Fintype α] (a:α) : Nat.card {x:α // x≠a}+1=Nat.card α:=by simp only [q0];exact jX a
lemma jh {Γ X:Type*} [Group Γ] [Finite Γ] [Finite X] [MulAction Γ X] (hfree:∀ (g:Γ) (x:X),g•x=x->g=1) : Nat.card Γ∣Nat.card X:=by have : Fintype Γ:=oF Γ;have : Fintype X:=oF X;simp only [q0];exact ve hfree
def jo (G:Subgroup (V F)):Set G :=
 {g:G | g≠1/\E g.1 0 0+E g.1 1 1≠0}
def zi {G:Subgroup (V F)} (g:G):Subgroup G :=
 centralizer {g}
omit [Fintype F] in
lemma z1 (h2:(2:F)=0) {G:Subgroup (V F)} {g h:G} (hg:g∈jo G) (hh:h∈zi g) (hhn:h≠1):h∈jo G:=by
 have h8:h.1*g.1=g.1*h.1 :=congrArg val (cZ.mp hh);obtain ⟨α,β,h7⟩:=vi h2 hg.2 h8
 have hβ : β≠0:=fun hz => vG h2 (fun he => hhn (Y he)) α
  (by simpa [hz] using h7)
 refine ⟨hhn,?_⟩
 rw [show E h.1 0 0+E h.1 1 1=β*(E g.1 0 0+E g.1 1 1) by
  have h9:=congrFun (congrFun h7 0) 0;have ya:=congrFun (congrFun h7 1) 1;simp [smul_eq_mul] at h9 ya;rw [h9,ya]
  calc α+β*E g.1 0 0+(α+β*E g.1 1 1)
      = (α+α)+β*(E g.1 0 0+E g.1 1 1):=by ring
    _ = β*(E g.1 0 0+E g.1 1 1):=by rw [zc h2,Qu]]
 exact Kp hβ hg.2
omit [Fintype F] in
lemma jI (h2:(2:F)=0) {G:Subgroup (V F)} {g h:G} (hg:g∈jo G) (hh:h∈jo G) (hmem:h∈zi g) : zi h=zi g:=by
 have h8:h.1*g.1=g.1*h.1 :=congrArg val (cZ.mp hmem);obtain ⟨α,β,h7⟩:=vi h2 hg.2 h8
 have hβ : β≠0:=fun hz => vG h2 (fun he => hh.1 (Y he)) α
  (by simpa [hz] using h7)
 ext x;simp only [zi,cZ]
 constructor
 · intro hx;have h9:E x.1*E h.1=E h.1*E x.1 :=congrArg (fun z:G => E z.1) hx;rw [h7,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Qf,Matrix.mul_smul,Matrix.smul_mul] at h9
   have ya:β•(E x.1*E g.1)=β•(E g.1*E x.1):=by simpa [Qs] using add_left_cancel h9
   exact Y (Y (by
     change E (x.1*g.1)=E (g.1*x.1);ext i j;have :=congrFun (congrFun ya i) j;simp only [Matrix.smul_apply,smul_eq_mul] at this;exact mul_left_cancel₀ hβ this))
 · intro hx;have yb:E x.1*E g.1=E g.1*E x.1 :=congrArg (fun z:G => E z.1) hx
   exact Y (Y (by
     change E (x.1*h.1)=E (h.1*x.1);simp only [zE,h7,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Qf,yb]))
lemma km (h2:(2:F)=0) {G:Subgroup (V F)} {g:G} (hg:g∈jo G) : Odd (Nat.card (zi g)):=by
 have : Fintype (zi g):=oF _;rw [q0]
 by_contra hev;rw [Nat.not_odd_iff_even] at hev
 obtain ⟨x,hx⟩:=exists_prime_orderOf_dvd_card 2 (even_iff_two_dvd.mp hev)
 have h7:x.1≠1:=fun h1 => by have : x=1:=Y h1;simp [this] at hx
 have h8:x.1.1*x.1.1=1:=by have :=pow_orderOf_eq_one x;rw [hx,pow_two] at this;exact congrArg (fun z:G => z.1) (congrArg val this)
 exact (z1 h2 hg x.2 h7).2 ((zN h2 x.1.1).mp h8)
omit [Fintype F] in
lemma jE {G:Subgroup (V F)} (g s:G) : zY s (zi g)=zi (s*g*s⁻¹):=by
 ext x;simp only [zY,Subgroup.mem_mk,zi,cZ]
 constructor
 · intro h;simpa [Qp] using congrArg (fun z:G => s*z*s⁻¹) h
 · intro h;simpa [Qp] using congrArg (fun z:G => s⁻¹*z*s) h
lemma vS (h2:(2:F)=0) {G:Subgroup (V F)} {g:G} (hg:g∈jo G) : Nat.card (jP (zi g) ⧸ (zi g).subgroupOf (jP (zi g)))=1\/Nat.card (jP (zi g) ⧸ (zi g).subgroupOf (jP (zi g)))=2:=by
 set N:=jP (zi g);have : Fintype (N ⧸ (zi g).subgroupOf N):=oF _;rw [q0]
 have yd:∀ n∈N,n*g*n⁻¹=g\/n*g*n⁻¹=g⁻¹:=fun n hn => by
  obtain ⟨α,β,h7⟩:=vi h2 hg.2 (congrArg val (cZ.mp ((hn g).mpr (cZ.mpr rfl))));have ya:(E n.1*E g.1*E n.1⁻¹) 0 0+(E n.1*E g.1*E n.1⁻¹) 1 1=E g.1 0 0+E g.1 1 1:=z7 g.1 n.1
  have hβ1:β=1:=mul_right_cancel₀ hg.2 (by
   have yg:=congrFun (congrFun h7 0) 0;have yh:=congrFun (congrFun h7 1) 1;simp [smul_eq_mul] at yg yh;rw [yg,yh] at ya
   calc β*(E g.1 0 0+E g.1 1 1)=(α+α)+β*(E g.1 0 0+E g.1 1 1):=by rw [zc h2,Qu]
    _ = α+β*E g.1 0 0+(α+β*E g.1 1 1):=by ring
    _ = E g.1 0 0+E g.1 1 1:=ya
    _ = 1*(E g.1 0 0+E g.1 1 1):=(Qy _).symm)
  have hα:α*(α+(E g.1 0 0+E g.1 1 1))=0:=by
   have h8:=zx h2 (n*g*n⁻¹).1;have yf:=zx h2 g.1;rw [h7,hβ1,one_smul] at h8;simp [smul_eq_mul] at h8
   calc α*(α+(E g.1 0 0+E g.1 1 1))=((α+E g.1 0 0)*(α+E g.1 1 1)+E g.1 0 1*E g.1 1 0)-(E g.1 0 0*E g.1 1 1+E g.1 0 1*E g.1 1 0):=by ring
    _ = 1-1:=by rw [h8,yf]
    _ = 0:=Kn 1
  rcases mul_eq_zero.mp hα with rfl | hαt
  · left;exact Y (Y (by change E (n*g*n⁻¹).1=E g.1;simpa [hβ1] using h7))
  · right;refine Y (Y ?_);change E (n*g*n⁻¹).1=E g⁻¹.1;rw [h7,hβ1,show α=E g.1 0 0+E g.1 1 1 by linear_combination hαt-zc h2 (E g.1 0 0+E g.1 1 1),one_smul,show E g⁻¹.1=E g.1⁻¹ from rfl,zu h2 g.1]
    ext i j;fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]
    · rw [Qs (E g.1 0 0),Qr,zc h2,Qt]
    · rw [Qr,zc h2,Qt]
 let f:N->Bool:=fun n => if n.1*g*n.1⁻¹=g then false else true
 let fQ:N ⧸ (zi g).subgroupOf N->Bool:=Quotient.lift f fun a b hab => by
  have hc:a.1⁻¹*b.1*g=g*(a.1⁻¹*b.1):=cZ.mp ((QuotientGroup.leftRel_apply (s:=(zi g).subgroupOf N)).mp hab)
  have yi:(a.1⁻¹*b.1)*g*(a.1⁻¹*b.1)⁻¹=g:=by calc a.1⁻¹*b.1*g*(a.1⁻¹*b.1)⁻¹=g*(a.1⁻¹*b.1)*(a.1⁻¹*b.1)⁻¹:=by rw [<- hc]
   _ = g:=by simp [Qp]
  simp [f,show b.1*g*b.1⁻¹=a.1*g*a.1⁻¹ by simpa [Qp] using congrArg (fun z:G => a.1*z*a.1⁻¹) yi]
 have yb:fJ fQ:=fun x y hxy => by
  obtain ⟨a,rfl⟩:=exists_rep x;obtain ⟨b,rfl⟩:=exists_rep y;change f a=f b at hxy;refine qI.mpr (cZ.mpr ?_)
  have h9:a.1*g*a.1⁻¹=b.1*g*b.1⁻¹:=by dsimp [f] at hxy;by_cases ha:a.1*g*a.1⁻¹=g <;> by_cases hb:b.1*g*b.1⁻¹=g <;> simp [ha,hb] at hxy ⊢;rw [(yd a.1 a.2).resolve_left ha,(yd b.1 b.2).resolve_left hb]
  simpa [Qp] using (congrArg (fun z:G => a.1⁻¹*z*b.1) h9).symm
 have hle:Fintype.card (N ⧸ (zi g).subgroupOf N)<=2:=by simpa using qw fQ yb
 have hpos:0 < Fintype.card (N ⧸ (zi g).subgroupOf N):=qz;omega
def zz (G:Subgroup (V F)):Setoid (jo G) :=
 {r:=fun g h => ∃ s:G,zi h.1=zY s (zi g.1),iseqv:=⟨fun g => ⟨1,by ext x;simp [zY]⟩,fun ⟨s,hs⟩ => ⟨s⁻¹,by ext x;rw [hs];simp [zY,Qp]⟩,fun ⟨s,hs⟩ ⟨t,ht⟩ => ⟨t*s,by ext x;rw [ht,hs];simp [zY,Qp]⟩⟩}
noncomputable def jJ (G:Subgroup (V F)):=Quotient (zz G)
noncomputable def jA (G:Subgroup (V F)) (q:jJ G):G:=q.out.1
noncomputable def zC (G:Subgroup (V F)) (q:jJ G):Subgroup G:=zi (jA G q)
noncomputable def zM (G:Subgroup (V F)) (q:jJ G):Subgroup G:=jP (zC G q)
lemma kn (h2:(2:F)=0) (G:Subgroup (V F)) (q:jJ G) : Nat.card {h:jo G // qM (zz G) h=q}*(Nat.card (zM G q ⧸ (zC G q).subgroupOf (zM G q))*Nat.card (zC G q))=Nat.card G*(Nat.card (zC G q)-1):=by
 have : Fintype (V F):=oF _;have : Finite G:=Subtype.finite;have h7:jA G q∈jo G:=q.out.2
 have h9:Nat.card (zM G q)=Nat.card (zM G q ⧸ (zC G q).subgroupOf (zM G q))*Nat.card (zC G q):=by have h1:=q6 ((zC G q).subgroupOf (zM G q));have yq:zC G q<=zM G q:=ky (zC G q);rwa [nC (Subgroup.subgroupOfEquivOfLe yq).toEquiv] at h1
 let f:(G ⧸ zM G q)×{x:zC G q // x≠1}->{h:jo G // qM (zz G) h=q}:=fun ⟨cs,x⟩ =>
  have h8:x.1.1≠1:=fun h => x.2 (Y h);have yi:x.1.1∈jo G:=z1 h2 h7 x.1.2 h8;have hT':cs.out*x.1.1*cs.out⁻¹∈jo G:=⟨fun h1 => h8 (by simpa [Qp] using congrArg (fun z:G => cs.out⁻¹*z*cs.out) h1),by change E (cs.out.1*x.1.1.1*cs.out.1⁻¹) 0 0+E (cs.out.1*x.1.1.1*cs.out.1⁻¹) 1 1≠0;rw [z7];exact yi.2⟩
  ⟨⟨cs.out*x.1.1*cs.out⁻¹,hT'⟩,(by
   have h1:(qM (zz G) ⟨cs.out*x.1.1*cs.out⁻¹,hT'⟩:jJ G)=qM (zz G) q.out:=Quotient.sound ⟨cs.out⁻¹,by
    change zi (jA G q)=zY cs.out⁻¹ (zi (cs.out*x.1.1*cs.out⁻¹));rw [jE,show cs.out⁻¹*(cs.out*x.1.1*cs.out⁻¹)*cs.out⁻¹⁻¹=x.1.1 by simp only [inv_inv,Qp,qO,Qx,inv_mul_cancel_left]];exact (jI h2 h7 yi x.1.2).symm⟩
   exact h1.trans (out_eq q))⟩
 have yc:Function.Bijective f:=⟨fun ⟨c1,x1⟩ ⟨c2,x2⟩ he => by
  have yd:c1.out*x1.1.1*c1.out⁻¹=c2.out*x2.1.1*c2.out⁻¹:=congrArg (fun z => z.1.1) he;have yl:=jI h2 h7 (z1 h2 h7 x1.1.2 (fun h => x1.2 (Y h))) x1.1.2;have ym:=jI h2 h7 (z1 h2 h7 x2.1.2 (fun h => x2.2 (Y h))) x2.1.2
  have yf:c2.out⁻¹*c1.out∈zM G q:=fun z => by
   calc (c2.out⁻¹*c1.out)*z*(c2.out⁻¹*c1.out)⁻¹∈zC G q↔(c2.out⁻¹*c1.out)*z*(c2.out⁻¹*c1.out)⁻¹∈zi x2.1.1:=by change _∈zi (jA G q)↔_;rw [<- ym]
    _ ↔ c1.out*z*c1.out⁻¹∈zi (c2.out*x2.1.1*c2.out⁻¹):=by rw [<- jE];simp [zY,Qp]
    _ ↔ c1.out*z*c1.out⁻¹∈zi (c1.out*x1.1.1*c1.out⁻¹):=by rw [<- yd]
    _ ↔ z∈zi x1.1.1:=by rw [<- jE];simp [zY,Qp]
    _ ↔ z∈zC G q:=by change _↔_∈zi (jA G q);rw [<- yl]
  have yn:c1=c2:=by rw [<- out_eq c1,<- out_eq c2];exact (qI.mpr yf).symm
  subst yn;exact pE rfl (Y (Y (by simpa [Qp] using congrArg (fun z:G => c1.out⁻¹*z*c1.out) yd))),
  fun ⟨⟨h,hT⟩,hq⟩ => by
   obtain ⟨s,hs⟩:=Quotient.exact (hq.trans (out_eq q).symm)
   have ye:s*h*s⁻¹∈zC G q:=by
    change s*h*s⁻¹∈zi (jA G q);rw [show zi (jA G q)=zY s (zi h) from hs];change s⁻¹*(s*h*s⁻¹)*s∈zi h
    have ya:h∈zi h:=by change h∈centralizer {h};exact cZ.mpr rfl
    simpa [Qp] using ya
   let cs:G ⧸ zM G q:=(s⁻¹:G);have yo:cs.out⁻¹*s⁻¹∈zM G q:=qI.mp (out_eq cs)
   have yr:cs.out⁻¹*h*cs.out∈zC G q:=by rw [← show (cs.out⁻¹*s⁻¹)*(s*h*s⁻¹)*(cs.out⁻¹*s⁻¹)⁻¹=cs.out⁻¹*h*cs.out by simp [Qp]];exact (yo _).mpr ye
   have h8:cs.out⁻¹*h*cs.out≠1:=fun h1 => hT.1 (by simpa [Qp] using congrArg (fun z:G => cs.out*z*cs.out⁻¹) h1);exact ⟨(cs,⟨⟨cs.out⁻¹*h*cs.out,yr⟩,fun h1 => h8 (congrArg val h1)⟩),Y (Y (by dsimp [f];simp [Qp]))⟩⟩
 have yb:Nat.card (G ⧸ zM G q)*(Nat.card (zC G q)-1)=Nat.card {h:jo G // qM (zz G) h=q}:=by have : Fintype (zC G q):=oF _;have hc:=nC (Equiv.ofBijective f yc);rw [Nat.card_prod,show Nat.card {x:zC G q // x≠1}=Nat.card (zC G q)-1 by have :=jn (1:zC G q);omega] at hc;exact hc
 have yh:Nat.card (G ⧸ zM G q)*(Nat.card (zM G q ⧸ (zC G q).subgroupOf (zM G q))*Nat.card (zC G q))=Nat.card G:=by have h1:=q6 (zM G q);rw [h9] at h1;exact h1.symm
 rw [<- yb,<- yh];ring
lemma kF (h2:(2:F)=0) (G:Subgroup (V F)) [Fintype (jJ G)] : (Nat.card (jo G):Z)/(Nat.card G:Z)=∑ q:jJ G,(1-1/(Nat.card (zC G q):Z)) / (Nat.card (zM G q ⧸ (zC G q).subgroupOf (zM G q)):Z):=by
 have : Fintype (V F):=oF _;have : Finite G:=Subtype.finite;have : Fintype G:=oF G;have : Fintype (jo G):=oF _
 have h9:Nat.card (jo G) =
  ∑ q:jJ G,Nat.card {h:jo G // qM (zz G) h=q}:=by
  have ya:(Σ q:jJ G,{h:jo G // qM (zz G) h=q})≃jo G :=
   { toFun:=fun p => p.2.1
     invFun:=fun h => ⟨qM (zz G) h,⟨h,rfl⟩⟩
     left_inv:=fun ⟨q,⟨h,hq⟩⟩ => by subst hq;rfl
     right_inv:=fun _ => rfl}
  rw [<- nC ya,q0,Fintype.card_sigma];refine qi rfl fun q _ => (q0).symm
 have h8:(0:Z) < Nat.card G:=cast_pos.mpr (by rw [q0];exact qz)
 have h7:∑ q:jJ G,(1-1/(Nat.card (zC G q):Z)) /
  (Nat.card (zM G q ⧸ (zC G q).subgroupOf (zM G q)):Z) =
  ∑ q:jJ G,(Nat.card {h:jo G // qM (zz G) h=q} : Z)/(Nat.card G:Z):=by
  refine qi rfl fun q _ => ?_
  have hc:=congrArg (fun n:ℕ => (n:Z)) (kn h2 G q)
  have hApos:0 < Nat.card (zC G q):=by have : Fintype (zC G q):=oF _;rw [q0];exact qz
  have hEpos:0 < Nat.card (zM G q ⧸ (zC G q).subgroupOf (zM G q)):=by have : Fintype (zM G q ⧸ (zC G q).subgroupOf (zM G q)):=oF _;rw [q0];exact qz
  push_cast at hc;rw [Kv (by omega:1<=Nat.card (zC G q)),Nat.cast_one] at hc;have hAQ:(Nat.card (zC G q):Z)≠0:=nZ.mpr (by omega);have hEQ:(Nat.card (zM G q ⧸ (zC G q).subgroupOf (zM G q)):Z)≠0 :=nZ.mpr (by omega);have hGQ:(Nat.card G:Z)≠0:=ne_of_gt h8;field_simp;nlinarith [hc]
 rw [h7,<- sum_div,h9,Nat.cast_sum]
def vK (h2:(2:F)=0) (G:Subgroup (V F)):Subgroup G :=
 {carrier:={g:G | E g.1 1 0=0}
  one_mem':=by simp
  mul_mem':=fun {a b} ha hb => by change E (a.1*b.1) 1 0=0;have ha':E a.1 1 0=0:=ha;have hb':E b.1 1 0=0:=hb;simp [qU,ha',hb']
  inv_mem':=fun {a} ha => by change E a.1⁻¹ 1 0=0;have ha':E a.1 1 0=0:=ha;simp [zu h2 a.1,ha']}
def zR (h2:(2:F)=0) (G:Subgroup (V F)):Subgroup G :=
 {carrier:={g:G | E g.1 1 0=0/\E g.1 0 0=1}
  one_mem':=by simp
  mul_mem':=fun {a b} ⟨ha1,ha0⟩ ⟨hb1,hb0⟩ =>
   ⟨by change E (a.1*b.1) 1 0=0;simp [qU,ha1,hb1],
    by change E (a.1*b.1) 0 0=1;simp [qU,ha0,hb0,hb1]⟩
  inv_mem':=fun {a} ⟨ha1,ha0⟩ => by
   have hd:E a.1 0 0*E a.1 1 1=1:=by simpa [ha1] using zx h2 a.1
   exact ⟨by change E a.1⁻¹ 1 0=0;simp [zu h2 a.1,ha1],
          by change E a.1⁻¹ 0 0=1;simpa [zu h2 a.1,ha0] using hd⟩}
def vy (h2:(2:F)=0) (G:Subgroup (V F)):vK h2 G →* Fˣ :=
 { toFun:=fun g =>
     { val:=E g.1.1 0 0
       inv:=E g.1.1 1 1
       val_inv:=by have h7:E g.1.1 1 0=0:=g.2;simpa [h7] using zx h2 g.1.1
       inv_val:=by have h7:E g.1.1 1 0=0:=g.2;simpa [h7,Qq] using zx h2 g.1.1}
   map_one':=by ext;simp
   map_mul':=fun a b => Units.ext (by
     have h8:E b.1.1 1 0=0:=b.2;change E (a.1.1*b.1.1) 0 0=E a.1.1 0 0*E b.1.1 0 0;simp [qU,h8])}
omit [Fintype F] in
lemma zL (h2:(2:F)=0) {G:Subgroup (V F)} {g:G} (hg:g∈zR h2 G) : g.1=U h2 (E g.1 0 1):=by
 have hd:E g.1 1 1=1:=by simpa [hg.1,hg.2] using zx h2 g.1
 exact zn hg.2 rfl hg.1 hd
omit [Fintype F] in
lemma vw (h2:(2:F)=0) {G:Subgroup (V F)} (g:vK h2 G) (z:F) : g.1.1*U h2 z*g.1.1⁻¹=U h2 ((vy h2 G g).val^2*z):=by
 have h7:E g.1.1 1 0=0:=g.2;have hd:E g.1.1 0 0*E g.1.1 1 1=1:=(vy h2 G g).val_inv
 refine zn
  (by simp [zu h2 g.1.1,qU,h7,hd])
  (by simp only [zE,vC,zu h2 g.1.1,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,h7,Qv,Qx,Qt]
      change _ = E g.1.1 0 0^2*z
      calc E g.1.1 0 0*E g.1.1 0 1+(E g.1.1 0 0*z+E g.1.1 0 1)*E g.1.1 0 0
          = (E g.1.1 0 0*E g.1.1 0 1+E g.1.1 0 0*E g.1.1 0 1) +
              E g.1.1 0 0^2*z:=by ring
        _ = E g.1.1 0 0^2*z:=by rw [zc h2,Qu])
  (by simp [zu h2 g.1.1,qU,h7])
  (by simp only [zE,vC,zu h2 g.1.1,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,h7,Qv,Qw,Qx,Qu]
      rw [Qq,hd])
omit [Fintype F] in
lemma v1 (h2:(2:F)=0) {G:Subgroup (V F)} (b:vK h2 G) (t:F) : U h2 t*b.1.1*(U h2 t)⁻¹=U h2 (((vy h2 G b).val^2+1)*t)*b.1.1:=by
 have h7:E b.1.1 1 0=0:=b.2;have hd:E b.1.1 0 0*E b.1.1 1 1=1:=(vy h2 G b).val_inv
 rw [vk];refine zn
  (by simp [qU,Matrix.vecMul,dotProduct,h7])
  (by simp only [zE,vC,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,h7,Qv,Qx,Qy,Qt]
      have h1:E b.1.1 0 0*t*E b.1.1 1 1=t:=by
        calc E b.1.1 0 0*t*E b.1.1 1 1=(E b.1.1 0 0*E b.1.1 1 1)*t:=by ring
          _ = t:=by rw [hd,Qy]
      change E b.1.1 0 0*t+(E b.1.1 0 1+t*E b.1.1 1 1) =E b.1.1 0 1+((E b.1.1 0 0)^2+1)*t*E b.1.1 1 1
      calc E b.1.1 0 0*t+(E b.1.1 0 1+t*E b.1.1 1 1)
          = E b.1.1 0 1+t*E b.1.1 1 1 +
              (E b.1.1 0 0*t*E b.1.1 1 1)*E b.1.1 0 0:=by rw [h1];ring
        _ = E b.1.1 0 1+((E b.1.1 0 0)^2+1)*t*E b.1.1 1 1:=by ring)
  (by simp [qU,Matrix.vecMul,dotProduct,h7])
  (by simp [qU,Matrix.vecMul,dotProduct,h7])
omit [Fintype F] in
lemma vH (h2:(2:F)=0) (g:V F) (z:F) : E (g⁻¹*U h2 z*g) 1 0=E g 1 0^2*z:=by
 simp only [zE,vC,zu h2 g,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,Qv,Qx,Qt]
 calc E g 1 0*E g 0 0+(E g 1 0*z+E g 0 0)*E g 1 0
     = (E g 1 0*E g 0 0+E g 1 0*E g 0 0)+E g 1 0^2*z:=by ring
   _ = E g 1 0^2*z:=by rw [zc h2,Qu]
lemma vj {Q:Type*} [Fintype Q] [DecidableEq Q] (q1:Q) (a eps:Q->ℕ) (m k c:ℕ) (hk8:8<=k) (hc3:3<=c) (hm2:2<=m) (hclass:1-1/((m:Z)*(k:Z)*(c:Z))=(1-1/(k:Z))/(c:Z)+((1-1/(c:Z))/(eps q1:Z)+∑ q∈univ.erase q1,(1-1/(a q:Z))/(eps q:Z))) (ha_ge3:∀ q:Q,3<=a q) (heps_12:∀ q:Q,eps q=1\/eps q=2) (hterm_ge:∀ q:Q,(1:Z)/3<=(1-1/(a q:Z))/(eps q:Z)) : ∃ q2:Q,q2≠q1/\(m:Z)*(k:Z)*((a q2:Z)-(c:Z))=2*(a q2:Z)*((m:Z)-1):=by
 set mQ:Z:=(m:Z);set kQ:Z:=(k:Z);set cQ:Z:=(c:Z)
 have ya:(0:Z) < mQ:=cast_pos.mpr (show 0 < m by omega)
 have h8:(0:Z) < kQ:=cast_pos.mpr (show 0 < k by omega)
 have h7:(0:Z) < cQ:=cast_pos.mpr (show 0 < c by omega)
 have yr:(2:Z)<=mQ:=by dsimp [mQ];exact_mod_cast hm2
 have yq:(8:Z)<=kQ:=by dsimp [kQ];exact_mod_cast hk8
 have yo:(3:Z)<=cQ:=by dsimp [cQ];exact_mod_cast hc3
 have yj:kQ≠0:=ne_of_gt h8;have yh:cQ≠0:=ne_of_gt h7
 have yz:1/(mQ*kQ*cQ) < 1/(kQ*cQ):=one_div_lt_one_div_of_lt (mul_pos h8 h7) (show kQ*cQ < mQ*kQ*cQ by rw [Qp];exact lt_mul_of_one_lt_left (mul_pos h8 h7) (by linarith only [yr]))
 have yc:(0:Z) < 1/(mQ*kQ*cQ):=div_pos one_pos (mul_pos (mul_pos ya h8) h7)
 have ys:eps q1=2:=by
  rcases heps_12 q1 with h1 | h2e
  · exfalso;rw [h1] at hclass;push_cast at hclass
    have yf:∑ q∈univ.erase q1,(1-1/(a q:Z))/(eps q:Z)=1/(kQ*cQ)-1/(mQ*kQ*cQ):=by
     have h2':=eq_sub_of_add_eq' (show ((1-1/kQ)/cQ+(1-1/cQ)/1)+∑ q∈univ.erase q1,(1-1/(a q:Z))/(eps q:Z)=1-1/(mQ*kQ*cQ) by rw [Qr];exact hclass.symm)
     rw [h2',show (1-1/kQ)/cQ+(1-1/cQ)/1=1-1/(kQ*cQ) by field_simp;ring];ring
    have yg:(0:Z) < ∑ q∈univ.erase q1,(1-1/(a q:Z))/(eps q:Z):=by rw [yf];linarith only [yz]
    obtain ⟨q0,y0⟩:(univ.erase q1).Nonempty:=by by_contra he;rw [Finset.not_nonempty_iff_eq_empty] at he;rw [he,sum_empty] at yg;exact lt_irrefl _ yg
    have yn:=(hterm_ge q0).trans (Finset.single_le_sum (f:=fun q:Q => (1-1/(a q:Z))/(eps q:Z)) (fun q _ => by linarith only [hterm_ge q]) y0)
    have yy:1/(kQ*cQ)<=(1:Z)/24:=one_div_le_one_div_of_le (by norm_num) (by nlinarith only [yq,yo]);rw [yf] at yn;linarith only [yn,yy,yc]
  · exact h2e
 rw [ys] at hclass;push_cast at hclass
 have h9:∑ q∈univ.erase q1,(1-1/(a q:Z))/(eps q:Z)=(1:Z)/2-1/(2*cQ)+1/(kQ*cQ)-1/(mQ*kQ*cQ):=by
  have h2':=eq_sub_of_add_eq' (show ((1-1/kQ)/cQ+(1-1/cQ)/2)+∑ q∈univ.erase q1,(1-1/(a q:Z))/(eps q:Z)=1-1/(mQ*kQ*cQ) by rw [Qr];exact hclass.symm)
  rw [h2',show (1-1/kQ)/cQ+(1-1/cQ)/2=(1:Z)/2+1/(2*cQ)-1/(kQ*cQ) by field_simp;ring];ring
 have yd:1/(kQ*cQ) < 1/(2*cQ):=one_div_lt_one_div_of_lt (mul_pos (by norm_num:(0:Z) < 2) h7) (mul_lt_mul_of_pos_right (by linarith only [yq]:(2:Z) < kQ) h7)
 have yb:(0:Z) < ∑ q∈univ.erase q1,(1-1/(a q:Z))/(eps q:Z):=by rw [h9];linarith only [yz,one_div_le_one_div_of_le (by norm_num:(0:Z) < 6) (by linarith only [yo]:(6:Z)<=2*cQ)]
 have yk:∑ q∈univ.erase q1,(1-1/(a q:Z))/(eps q:Z) < (1:Z)/2:=by rw [h9];linarith only [yd,yc]
 have yi:(univ.erase q1).card=1:=by
  have hge1:1<=(univ.erase q1).card:=card_pos.mpr (by by_contra he;rw [Finset.not_nonempty_iff_eq_empty] at he;rw [he,sum_empty] at yb;exact lt_irrefl _ yb)
  have yl:((univ.erase q1).card:Z)*(1/3)<=∑ q∈univ.erase q1,(1-1/(a q:Z))/(eps q:Z):=by have h:=qt fun (q:Q) (_:q∈univ.erase q1) => hterm_ge q;rwa [Q5,nsmul_eq_mul] at h
  have hlt2:(univ.erase q1).card < 2:=by exact_mod_cast (by linarith only [yl,yk]:((univ.erase q1).card:Z) < 2)
  omega
 obtain ⟨q2,ye⟩:=Finset.card_eq_one.mp yi;have ym:q2≠q1:=(mem_erase.mp (ye ▸ Finset.mem_singleton_self q2)).1;rw [ye,sum_singleton] at h9
 have yt:eps q2=2:=by
  rcases heps_12 q2 with h1 | h2e
  · exfalso;rw [h1] at h9;push_cast at h9;have yx:1/(a q2:Z)<=(1:Z)/3:=one_div_le_one_div_of_le (by norm_num:(0:Z) < 3) (by exact_mod_cast ha_ge3 q2);linarith only [h9,yx,yd,yc]
  · exact h2e
 rw [yt] at h9;push_cast at h9;refine ⟨q2,ym,?_⟩;have :(a q2:Z)≠0:=nZ.mpr (by have :=ha_ge3 q2;omega);have :mQ≠0:=ne_of_gt ya;field_simp at h9;linarith only [h9]
lemma vE (h2:(2:F)=0) (G:Subgroup (V F)) (hS:S h2∈G) (K0:AddSubgroup F) (hK0:∀ y:F,y∈K0↔U h2 y∈G) (h1K:(1:F)∈K0) (hk8:8<=Nat.card K0) : ∀ a b:F,a∈K0->b∈K0->a*b∈K0:=by
 have : Fintype (V F):=oF _;have : Fintype G:=oF G;have : Fintype K0:=oF K0;let B:=vK h2 G;let h9:=zR h2 G;let h8:=vy h2 G;let C:Subgroup Fˣ:=h8.range;let U2:=U h2;let S2:=S h2;let uG (z:K0):G:=⟨U2 z.1,(hK0 _).mp z.2⟩;set k:=Nat.card K0;set c:=Nat.card C;set m:=Nat.card (G ⧸ B);have ya:Nat.card h9=k:=nC {toFun:=fun g => ⟨E g.1.1 0 1,(hK0 _).mpr (by rw [<- zL h2 g.2];exact g.1.2)⟩,invFun:=fun y => ⟨uG y,by simp [h9,zR,uG,U2]⟩,left_inv:=fun g => Y (Y (zL h2 g.2).symm),right_inv:=fun y => Y (by simp [uG,U2])}
 have op:Nat.card B=k*c:=by
  have hc9:h8.ker=h9.subgroupOf B:=by ext g;simp only [MonoidHom.mem_ker,Units.ext_iff,Units.val_one,Subgroup.mem_subgroupOf];exact ⟨fun h => ⟨g.2,h⟩,fun h => h.2⟩
  have h1:=q6 h8.ker;rw [nC (QuotientGroup.quotientKerEquivRange h8).toEquiv,show Nat.card h8.ker=k by rw [hc9,nC (Subgroup.subgroupOfEquivOfLe (fun _ (hg:_∈h9) => hg.1)).toEquiv,ya],Qq] at h1;exact h1
 have yk:Nat.card G=m*k*c:=by have h1:=q6 B;rw [op] at h1;linarith
 have yh:∀ u∈C,∀ z∈K0,u.val^2*z∈K0:=by rintro u ⟨g,rfl⟩ z hz;rw [hK0,<- vw h2 g z];exact G.mul_mem (G.mul_mem g.1.2 ((hK0 z).mp hz)) (G.inv_mem g.1.2)
 have y7:fJ (fun u:Fˣ => u.val^2):=fun u v huv => by have h0:=QI (show (u.val+v.val)^2=0 by rw [zr h2,show u.val^2=v.val^2 from huv,zc h2]);exact Units.ext (by linear_combination h0-zc h2 v.val)
 have y8:Nat.card {y:K0 // y≠0}=k-1:=by have :=jn (0:K0);omega
 have yl:c∣k-1:=by
  let : MulAction C {y:K0 // y≠0}:={smul:=fun u y => ⟨⟨u.1.val^2*y.1.1,yh u.1 u.2 y.1.1 y.1.2⟩,fun h0 => y.2 (Y ((mul_eq_zero.mp (congrArg val h0)).resolve_left (Kq 2 u.1.ne_zero)))⟩,one_smul:=fun y => Y (Y (by change (1:F)^2*y.1.1=y.1.1;simp)),mul_smul:=fun u v y => Y (Y (by change (u.1.val*v.1.val)^2*y.1.1=u.1.val^2*(v.1.val^2*y.1.1);rw [Kk,Qp]))}
  rw [<- y8];exact jh fun u y h => by have he:u.1.val^2*y.1.1=y.1.1:=congrArg (fun z => z.1.1) h;have h1:u.1.val^2=1:=mul_right_cancel₀ (fun h0 => y.2 (Y h0)) (by rw [he,Qy]);exact Y (y7 (by change u.1.val^2=(1:F)^2;rw [h1,one_pow]))
 have hb3:k+1<=m:=by
  have : Fintype (G ⧸ B):=oF _
  let f:Option K0->G ⧸ B:=fun o => match o with | none => (1:G) | some z => (uG z*⟨S2,hS⟩:G)
  have o5:fJ f:=fun o1 o2 he => by
   cases o1 <;> cases o2
   · rfl
   · have yu:=qI.mp he;simp [B,vK,qU,uG,U2,S2] at yu
   · have yu:=qI.mp he.symm;simp [B,vK,qU,uG,U2,S2] at yu
   · rename_i z w;have yv:E ((U2 z.1*S2)⁻¹*(U2 w.1*S2)) 1 0=0:=qI.mp he
     rw [_root_.mul_inv_rev,v0,vk,Qp,<- Qp (U2 z.1),jM,<- Qp S2,vQ] at yv;simp at yv;exact congrArg some (Y (by linear_combination yv-zc h2 w.1))
  have y6:=qw f o5;rw [<- q0,<- q0] at y6;simpa [q0,Fintype.card_option,k,m] using y6
 have ob:k∣m-1:=by
  have : Fintype (G ⧸ B):=oF _;have hd7:Nat.card {q:G ⧸ B // q≠(1:G)}=m-1:=by have :=jn ((1:G):G ⧸ B);omega
  let : MulAction h9 {q:G ⧸ B // q≠(1:G)}:={smul:=fun p q => ⟨p.1•q.1,fun h => q.2 (by
   obtain ⟨g,hg⟩:=exists_rep q.1;rw [<- hg] at h ⊢
   have x5:p.1*g∈B:=by have :=B.inv_mem (qI.mp h);simpa using this
   have yi:E (p.1.1*g.1) 1 0=0:=x5;rw [zL h2 p.2] at yi;exact (qI.mpr (by simpa [B,vK,qU,sum_univ_two] using yi)).symm)⟩,one_smul:=fun q => Y (one_smul G q.1),mul_smul:=fun a b q => Y (mul_smul a.1 b.1 q.1)}
  rw [<- hd7,<- ya];exact jh fun p q h => by
   obtain ⟨g,hg⟩:=exists_rep q.1;have x4:((p.1*g:G):G ⧸ B)=(g:G ⧸ B):=by have hv:p.1•q.1=q.1:=congrArg val h;rwa [<- hg] at hv
   have yi:E (g.1⁻¹*U h2 (E p.1.1 0 1)*g.1) 1 0=0:=by rw [<- zL h2 p.2];simpa [B,vK,Qp] using qI.mp x4.symm
   rw [vH] at yi;have y5:E g.1 1 0≠0:=fun hz => q.2 (by rw [<- hg];exact (qI.mpr (by simpa [B,vK] using hz)).symm);exact Y (Y (by rw [zL h2 p.2,(mul_eq_zero.mp yi).resolve_left (Kq 2 y5),z9];rfl))
 have ys:IsPGroup 2 h9:=fun g => ⟨1,Y (Y (by change g.1.1^2=1;rw [pow_two,zL h2 g.2,jM,zc h2,z9]))⟩
 obtain ⟨e,ye⟩:∃ e:ℕ,k=2^e:=by have :=IsPGroup.iff_card.mp ys;rwa [ya] at this
 have x2:3<=e:=by by_contra hlt;push Not at hlt;have hd4:2^e<=4:=(pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp hlt)).trans (by norm_num);rw [<- ye] at hd4;omega
 have oz:0 < c:=by have : Fintype C:=oF _;rw [show c=Nat.card C from rfl,q0];exact qz
 have og:Odd c:=by obtain ⟨t,ht⟩:Even k:=⟨2^(e-1),by rw [ye,<- two_mul,<- pow_succ',Kz (by omega:1<=e)]⟩;have hk1:Odd (k-1):=⟨t-1,by omega⟩;exact hk1.of_dvd_nat yl
 have oj:Odd m:=by
  rcases ob with ⟨t,ht⟩;refine ⟨2^(e-1)*t,?_⟩
  have : k*t=2*(2^(e-1)*t):=by rw [ye,show 2^e=2*2^(e-1) by rw [<- pow_succ',Kz (by omega:1<=e)]];ring
  omega
 have yx:∀ g:G,E g.1 0 0+E g.1 1 1=0->∃ s:G,s⁻¹*g*s∈h9:=fun g htr => by
  have ov:g*g=1:=Y ((zN h2 g.1).mpr htr)
  have x3:IsPGroup 2 (Subgroup.zpowers g):=fun ⟨_,hx⟩ => by obtain ⟨n,rfl⟩:=Subgroup.mem_zpowers_iff.mp hx;exact ⟨1,Y (by change (g^n)^2=1;rw [show (g^n)^2=(g^n)^(2:ℕ) from rfl,<- zpow_natCast,<- _root_.zpow_mul,Qq n ((2:ℕ):ℤ),_root_.zpow_mul,zpow_natCast,pow_two,ov,_root_.one_zpow])⟩
  obtain ⟨S1,hb9⟩:=x3.exists_le_sylow
  have x1:∀ {Q:Subgroup G},IsPGroup 2 Q->h9<=Q->Q=h9:=fun {Q} hQp y6 => by
   obtain ⟨eQ,heQ⟩:=hQp.exists_card_eq;have yr:k∣Nat.card Q:=ya ▸ Subgroup.card_dvd_of_le y6;have yt:Nat.card Q∣m*k*c:=yk ▸ Subgroup.card_subgroup_dvd_card Q;have ha6:e<=eQ:=(Nat.pow_dvd_pow_iff_le_right (by norm_num:1 < 2)).mp (by rw [ye,heQ] at yr;exact yr)
   have om:2^(eQ-e)∣m*c:=by rw [heQ,ye,show m*2^e*c=2^e*(m*c) by ring,show 2^eQ=2^e*2^(eQ-e) by rw [<- Kj,Nat.add_sub_of_le ha6]] at yt;exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (Kq e (by norm_num)))).mp yt
   have hee:eQ=e:=by by_contra hne;have h2d:2∣m*c:=(qC 2 (by omega:eQ-e≠0)).trans om;rcases oj.mul og with ⟨t,ht⟩;omega
   have : Fintype h9:=oF _;have : Fintype Q:=oF _;exact (Subgroup.eq_of_le_of_card_ge y6 (by rw [ya,ye,heQ,hee])).symm
  let S0:Sylow 2 G:=⟨h9,ys,x1⟩;obtain ⟨s,hs⟩:=MulAction.exists_smul_eq G S1 S0;refine ⟨s⁻¹,?_⟩
  have x4:s*g*s⁻¹∈S0.toSubgroup:=by change s•S1=S0 at hs;rw [<- hs];exact Subgroup.mem_map_of_mem _ (hb9 (Subgroup.mem_zpowers g))
  simpa [inv_inv] using x4
 have oe:Nat.card {g:G // g≠1/\E g.1 0 0+E g.1 1 1=0}=m*(k-1):=by
  let f:(G ⧸ B)×{y:K0 // y≠0}->{g:G // g≠1/\E g.1 0 0+E g.1 1 1=0}:=fun ⟨q,y⟩ => ⟨q.out*uG y.1*q.out⁻¹,⟨fun h => y.2 (Y (by simpa [Qp,uG,U2] using congrArg (fun z:G => E (q.out⁻¹*z*q.out).1 0 1) h)),by change E (q.out.1*U2 y.1.1*q.out.1⁻¹) 0 0+E (q.out.1*U2 y.1.1*q.out.1⁻¹) 1 1=0;rw [z7];simp [U2,zc h2]⟩⟩
  have o4:Function.Bijective f:=⟨fun ⟨q1,y1⟩ ⟨q2,y2⟩ he => by
   have y0:(q2.out⁻¹*q1.out)*uG y1.1*(q2.out⁻¹*q1.out)⁻¹=uG y2.1:=by simpa [f,Qp] using congrArg (fun z:G => q2.out⁻¹*z*q2.out) (congrArg val he)
   have yi:E ((q2.out⁻¹*q1.out).1⁻¹*U2 y2.1.1*(q2.out⁻¹*q1.out).1) 1 0=0:=by simpa [Qp,uG,U2] using congrArg (fun z:G => E ((q2.out⁻¹*q1.out)⁻¹*z*(q2.out⁻¹*q1.out)).1 1 0) y0.symm
   rw [vH] at yi;have hqq:q1=q2:=by rw [<- out_eq q1,<- out_eq q2];exact (qI.mpr (QI ((mul_eq_zero.mp yi).resolve_right fun h0 => y2.2 (Y h0)))).symm
   subst hqq;exact pE rfl (Y (Y (by simpa [uG,U2] using congrArg (fun z:G => E z.1 0 1) y0))),
   fun ⟨g,hgn,htr⟩ => by
    obtain ⟨s,hs⟩:=yx g htr;let q:G ⧸ B:=(s:G ⧸ B);have hb:q.out⁻¹*s∈B:=qI.mp (out_eq q)
    have y4:q.out⁻¹*g*q.out∈h9:=by
     have h1:(q.out⁻¹*s)*(s⁻¹*g*s)*(q.out⁻¹*s)⁻¹=q.out⁻¹*g*q.out:=by simp [Qp]
     rw [<- h1];exact ⟨by change E ((q.out⁻¹*s).1*(s⁻¹*g*s).1*(q.out⁻¹*s).1⁻¹) 1 0=0;rw [zL h2 hs,vw h2 ⟨q.out⁻¹*s,hb⟩];simp,by change E ((q.out⁻¹*s).1*(s⁻¹*g*s).1*(q.out⁻¹*s).1⁻¹) 0 0=1;rw [zL h2 hs,vw h2 ⟨q.out⁻¹*s,hb⟩];simp⟩
    let yw:=E (q.out⁻¹*g*q.out).1 0 1;have hyK:yw∈K0:=(hK0 yw).mpr (by rw [<- zL h2 y4];exact (q.out⁻¹*g*q.out).2);have hy0:yw≠0:=fun hz => hgn (by have h1:q.out⁻¹*g*q.out=1:=Y (by rw [zL h2 y4,show E (q.out⁻¹*g*q.out).1 0 1=0 from hz,z9];rfl);simpa [Qp] using congrArg (fun z:G => q.out*z*q.out⁻¹) h1);exact ⟨(q,⟨⟨yw,hyK⟩,fun h => hy0 (congrArg val h)⟩),Y (by change q.out*uG ⟨yw,hyK⟩*q.out⁻¹=g;rw [show uG ⟨yw,hyK⟩=q.out⁻¹*g*q.out from Y (zL h2 y4).symm];simp [Qp])⟩⟩
  have hc:=nC (Equiv.ofBijective f o4);rw [Nat.card_prod,y8] at hc;exact hc.symm
 have hb7:1+m*(k-1)+Nat.card (jo G)=Nat.card G:=by
  have : Fintype {g:G // g=1}:=oF _;have : Fintype {g:G // g≠1/\E g.1 0 0+E g.1 1 1=0}:=oF _;have : Fintype (jo G):=oF _;set A:=univ.filter fun g:G => g=1;set D:=univ.filter fun g:G => g≠1/\E g.1 0 0+E g.1 1 1=0;set T:=univ.filter fun g:G => g∈jo G
  have h1:A.card=1:=by rw [show A={1} by ext g;simp [A],K1]
  have ht0:D.card=m*(k-1):=by rw [<- card_subtype,<- q0];exact oe
  have hTc:T.card=Nat.card (jo G):=by rw [<- card_subtype,<- q0]
  have o7:A ∪ D ∪ T=univ:=by ext g;simp only [A,D,T,mem_union,qB,qd,true_and,iff_true];change (g=1\/g≠1/\E g.1 0 0+E g.1 1 1=0)\/(g≠1/\E g.1 0 0+E g.1 1 1≠0);tauto
  have os:Disjoint A D:=fD.mpr fun g h1 h2 => (qB.mp h2).2.1 (qB.mp h1).2
  have hd2:Disjoint (A ∪ D) T:=fD.mpr fun g h1 h2 => by rcases mem_union.mp h1 with ha | hb <;> [exact (qB.mp h2).2.1 (qB.mp ha).2;exact (qB.mp h2).2.2 (qB.mp hb).2.2]
  rw [show Nat.card G=(univ:Finset G).card by rw [q0,Q4],<- o7,card_union_of_disjoint hd2,card_union_of_disjoint os,h1,ht0,hTc]
 let : Fintype (jJ G):=@oF _ (Finite.of_surjective (qM (zz G)) Quotient.mk_surjective);let a (q:jJ G):ℕ:=Nat.card (zC G q);let yb (q:jJ G):ℕ:=Nat.card (zM G q ⧸ (zC G q).subgroupOf (zM G q));have hb4:(m:Z)≠0:=nZ.mpr (by omega);have ha8:(k:Z)≠0:=nZ.mpr (by omega);have x6:(c:Z)≠0:=nZ.mpr (by omega)
 have yc:1-1/((m:Z)*(k:Z)*(c:Z))=(1-1/(k:Z))/(c:Z)+∑ q:jJ G,(1-1/(a q:Z))/(yb q:Z):=by
  have hp:=congrArg (fun n:ℕ => (n:Z)) hb7;rw [yk] at hp;push_cast at hp;rw [Kv (by omega:1<=k),Nat.cast_one] at hp;have ot:=congrArg (fun z:Z => (z-1)/((m:Z)*(k:Z)*(c:Z))) hp;simp only [Qr,add_sub_cancel_left] at ot
  rw [add_div,show ((m:Z)*((k:Z)-1))/((m:Z)*(k:Z)*(c:Z))=(1-1/(k:Z))/(c:Z) by field_simp,show (Nat.card (jo G):Z)/((m:Z)*(k:Z)*(c:Z))=∑ q:jJ G,(1-1/(a q:Z))/(yb q:Z) by rw [show (m:Z)*(k:Z)*(c:Z)=(Nat.card G:Z) by exact_mod_cast yk.symm];exact kF h2 G] at ot
  rw [show 1-1/((m:Z)*(k:Z)*(c:Z))=((m:Z)*(k:Z)*(c:Z)-1)/((m:Z)*(k:Z)*(c:Z)) by field_simp,<- ot]
 have yy:∀ q:jJ G,3<=a q:=fun q => by
  have : Fintype (zC G q):=oF _;have ou:jA G q∈jo G:=q.out.2
  have hc6:2<=a q:=by rw [show a q=Fintype.card (zC G q) from q0];exact (show ({1,⟨jA G q,cZ.mpr rfl⟩}:Finset (zC G q)).card=2 by rw [Finset.card_pair];exact fun he => ou.1 (congrArg val he).symm).symm.trans_le (K6 _)
  rcases km h2 ou with ⟨t,ht⟩;change Nat.card (zC G q)=2*t+1 at ht;dsimp [a] at hc6 ⊢;omega
 have yf:∀ q:jJ G,(1:Z)/3<=(1-1/(a q:Z))/(yb q:Z):=fun q => by
  have ha3:(3:Z)<=a q:=by exact_mod_cast yy q
  have he2:(yb q:Z)<=2:=by exact_mod_cast (by have hnq:yb q=1\/yb q=2:=vS h2 q.out.2;rcases hnq with h1 | h2e <;> omega:yb q<=2)
  have : Fintype (zM G q ⧸ (zC G q).subgroupOf (zM G q)):=oF _;have o3:(0:Z) < yb q:=cast_pos.mpr (by change 0 < Nat.card _;rw [q0];exact qz)
  have hd5:(2:Z)/3<=1-1/(a q:Z):=by linarith [one_div_le_one_div_of_le (by norm_num:(0:Z) < 3) ha3]
  calc (1:Z)/3=((2:Z)/3)/2:=by norm_num
   _ <= (1-1/(a q:Z))/2:=div_le_div_of_nonneg_right hd5 (by norm_num)
   _ <= (1-1/(a q:Z))/(yb q:Z):=div_le_div_of_nonneg_left (by linarith) o3 he2
 have yd:(0:Z) < m:=cast_pos.mpr (by omega);have ym:(0:Z) < k:=cast_pos.mpr (by omega)
 have yz:3<=c:=by
  by_contra hlt;push Not at hlt;have hc1:c=1:=by rcases og with ⟨t,ht⟩;omega
  have ow:∑ q:jJ G,(1-1/(a q:Z))/(yb q:Z)=((m:Z)-1)/((m:Z)*(k:Z)):=by rw [hc1] at yc;push_cast at yc;field_simp at yc ⊢;linarith
  have hd6:(0:Z) < ∑ q:jJ G,(1-1/(a q:Z))/(yb q:Z):=by
   rw [ow]
   have :(9:Z)<=(m:Z):=by exact_mod_cast (by omega:9<=m)
   exact div_pos (by linarith) (mul_pos yd ym)
  obtain ⟨q0,_⟩:(univ:Finset (jJ G)).Nonempty:=by by_contra he;rw [Finset.not_nonempty_iff_eq_empty] at he;simp [he] at hd6
  have hbig:(1:Z)/3<=∑ q:jJ G,(1-1/(a q:Z))/(yb q:Z):=(yf q0).trans (Finset.single_le_sum (f:=fun q:jJ G => (1-1/(a q:Z))/(yb q:Z)) (fun q _ => by linarith [yf q]) (qd q0))
  have hsmall:((m:Z)-1)/((m:Z)*(k:Z)) < (1:Z)/3:=by
   have hc8:(8:Z)<=k:=by exact_mod_cast hk8
   rw [div_lt_div_iff₀ (mul_pos yd ym) (by norm_num)]
   have hmk:8*(m:Z)<=(m:Z)*(k:Z):=by rw [Qq (8:Z)];exact mul_le_mul_of_nonneg_left hc8 yd.le
   linarith
  linarith
 obtain ⟨g0,oi⟩:∃ g0:B,h8 g0≠1:=by
  by_contra h;push Not at h;have : Fintype C:=oF _
  have y6:Fintype.card C<=1:=(Finset.card_le_card (s:=univ) (t:=({1}:Finset C)) fun ⟨_,g,hg⟩ _ => by simp [Subtype.ext_iff,<- hg,h g]).trans (by simp)
  rw [show c=Fintype.card C from q0] at yz;omega
 set u0:Fˣ:=h8 g0;have yo:u0.val≠1:=fun h1 => oi (Units.ext h1)
 have y3:g0.1∈jo G:=⟨fun h1 => oi (Units.ext (by change E g0.1.1 0 0=1;simp [h1])),fun htr => yo (zK h2 (by
  have h11:E g0.1.1 1 1=u0.val:=by change u0.val+E g0.1.1 1 1=0 at htr;linear_combination htr-zc h2 u0.val
  have :=u0.val_inv;change u0.val*E g0.1.1 1 1=1 at this;rwa [h11,<- sq] at this))⟩
 have yn:∀ w:Fˣ,w∈C->w.val≠1->∀ z∈K0,∃ t∈K0,(w.val^2+1)*t=z:=fun w hw hw1 z hz => by have hw2:w.val^2+1≠0:=fun h0 => hw1 (zK h2 (by linear_combination h0-zc h2 1));let φ:K0->K0:=fun t => ⟨(w.val^2+1)*t.1,by rw [add_mul,Qy];exact K0.add_mem (yh w hw t.1 t.2) t.2⟩;obtain ⟨t,ht⟩:=fI.mp (fun (x y:K0) (hxy:φ x=φ y) => Y (mul_left_cancel₀ hw2 (congrArg val hxy))) ⟨z,hz⟩;exact ⟨t.1,t.2,congrArg val ht⟩
 have h7:zi g0.1<=B:=fun h hh => by have yi:=congrFun (congrFun (congrArg (fun z:G => E z.1) (cZ.mp hh)) 1) 0;have y5:E g0.1.1 1 0=0:=g0.2;simp [qU,y5] at yi;change E h.1 1 0=0;by_contra hne;have hc7:E g0.1.1 1 1=u0.val:=mul_right_cancel₀ hne (by change E g0.1.1 1 1*E h.1 1 0=E g0.1.1 0 0*E h.1 1 0;rw [Qq (E g0.1.1 0 0)];exact yi.symm);exact yo (zK h2 (by have :=u0.val_inv;change u0.val*E g0.1.1 1 1=1 at this;rwa [hc7,<- sq] at this))
 have yq:∀ b:B,∃ (h:G) (hh:h∈zi g0.1),h8 ⟨h,h7 hh⟩=h8 b:=fun b => by
  have hmB:=B.mul_mem (B.mul_mem (B.mul_mem b.2 g0.2) (B.inv_mem b.2)) (B.inv_mem g0.2)
  have oh:b.1*g0.1*b.1⁻¹*g0.1⁻¹∈h9:=⟨hmB,congrArg Units.val (show h8 (b*g0*b⁻¹*g0⁻¹)=1 by rw [QA,QA,QA,QE,QE,Qq (h8 b) (h8 g0),mul_inv_cancel_right,qN])⟩
  let z:=E (b.1*g0.1*b.1⁻¹*g0.1⁻¹).1 0 1;have on:z∈K0:=(hK0 z).mpr (by rw [<- zL h2 oh];exact (b.1*g0.1*b.1⁻¹*g0.1⁻¹).2);obtain ⟨t,yg,od⟩:=yn u0 ⟨g0,rfl⟩ yo z on;let ut:G:=uG ⟨t,yg⟩;let h:G:=ut⁻¹*b.1
  have oa:h∈zi g0.1:=cZ.mpr (by
   have h1:b.1*g0.1*b.1⁻¹=uG ⟨z,on⟩*g0.1:=by
    calc b.1*g0.1*b.1⁻¹=(b.1*g0.1*b.1⁻¹*g0.1⁻¹)*g0.1:=by simp [Qp]
     _ = uG ⟨z,on⟩*g0.1:=congrArg (·*g0.1) (Y (zL h2 oh))
   have h2':ut*g0.1*ut⁻¹=uG ⟨z,on⟩*g0.1:=Y (by change U2 t*g0.1.1*(U2 t)⁻¹=U2 z*g0.1.1;rw [<- od];exact v1 h2 g0 t)
   have h3:h*g0.1*h⁻¹=g0.1:=by
    change (ut⁻¹*b.1)*g0.1*(ut⁻¹*b.1)⁻¹=g0.1
    calc (ut⁻¹*b.1)*g0.1*(ut⁻¹*b.1)⁻¹=ut⁻¹*(b.1*g0.1*b.1⁻¹)*ut:=by simp [Qp]
     _ = ut⁻¹*(ut*g0.1*ut⁻¹)*ut:=by rw [h1,<- h2']
     _ = g0.1:=by simp [Qp]
   simpa [Qp] using congrArg (·*h) h3)
  refine ⟨h,oa,?_⟩;change h8 (⟨ut⁻¹,by simp [ut,uG,U2,vK]⟩*b)=h8 b;rw [QA,show h8 ⟨ut⁻¹,by simp [ut,uG,U2,vK]⟩=1 from Units.ext (by change E (U2 t)⁻¹ 0 0=1;simp [U2,vk]),Qy]
 have ok:Nat.card (zi g0.1)=c:=by
  let φ:zi g0.1 →* C:={toFun:=fun h => ⟨h8 ⟨h.1,h7 h.2⟩,⟨h.1,h7 h.2⟩,rfl⟩,map_one':=Y (Units.ext (by simp [h8,vy])),map_mul':=fun x y => Y (QA h8 ⟨x.1,h7 x.2⟩ ⟨y.1,h7 y.2⟩)}
  exact nC (Equiv.ofBijective φ ⟨fun x y hxy => by
   have yu:=(zi g0.1).mul_mem x.2 ((zi g0.1).inv_mem y.2)
   have hP:x.1*y.1⁻¹∈h9:=⟨h7 yu,congrArg Units.val (show h8 (⟨x.1,h7 x.2⟩*⟨y.1,h7 y.2⟩⁻¹)=1 by rw [QA,QE,show h8 ⟨x.1,h7 x.2⟩=h8 ⟨y.1,h7 y.2⟩ from congrArg val hxy,qN])⟩
   by_contra hne;exact (z1 h2 y3 yu (fun h1 => hne (Y (mul_inv_eq_one.mp h1)))).2 ((zN h2 _).mp (by rw [zL h2 hP,jM,zc h2,z9]))
   ,fun ⟨_,b,hb⟩ => by obtain ⟨h,hh,o0⟩:=yq b;exact ⟨⟨h,hh⟩,Y (o0.trans hb)⟩⟩)
 have yj:∀ b:G,b∈B->b ∉ h9->∃ s:G,s*b*s⁻¹∈zi g0.1:=fun b hb hbp => by
  obtain ⟨h,hh,o0⟩:=yq ⟨b,hb⟩;have o8:(h8 ⟨h,h7 hh⟩).val≠1:=fun h1 => hbp ⟨hb,(congrArg Units.val o0).symm.trans h1⟩
  have oq:b*h⁻¹∈h9:=⟨B.mul_mem hb (B.inv_mem (h7 hh)),congrArg Units.val (show h8 (⟨b,hb⟩*⟨h,h7 hh⟩⁻¹)=1 by rw [QA,QE,o0,qN])⟩
  have on:E (b*h⁻¹).1 0 1∈K0:=(hK0 _).mpr (by rw [<- zL h2 oq];exact (b*h⁻¹).2);obtain ⟨t,yg,od⟩:=yn _ ⟨⟨h,h7 hh⟩,rfl⟩ o8 _ on
  have y0:uG ⟨t,yg⟩*h*(uG ⟨t,yg⟩)⁻¹=b:=by simpa [Qp] using (Y (by change U2 t*h.1*(U2 t)⁻¹=(b*h⁻¹).1*h.1;rw [v1 h2 ⟨h,h7 hh⟩ t,od,<- zL h2 oq]):uG ⟨t,yg⟩*h*(uG ⟨t,yg⟩)⁻¹=(b*h⁻¹)*h)
  exact ⟨(uG ⟨t,yg⟩)⁻¹,by rw [<- y0];simpa [Qp] using hh⟩
 let q1:jJ G:=qM (zz G) ⟨g0.1,y3⟩
 have oy:a q1=c:=by
  obtain ⟨s,hs⟩:=Quotient.exact (out_eq q1)
  have hAq:zC G q1=zY s⁻¹ (zi g0.1):=by change zi (jA G q1)=zY s⁻¹ (zi g0.1);ext x;rw [show zi g0.1=zY s (zi (jA G q1)) from hs];simp [zY,Qp]
  calc a q1=Nat.card (zY s⁻¹ (zi g0.1)):=by change Nat.card (zC G q1)=_;rw [hAq]
   _ = Nat.card (zi g0.1):=nC {toFun:=fun x => ⟨s*x.1*s⁻¹,by simpa [inv_inv] using (show s⁻¹⁻¹*x.1*s⁻¹∈zi g0.1 from x.2)⟩,invFun:=fun x => ⟨s⁻¹*x.1*s,by change s⁻¹⁻¹*(s⁻¹*x.1*s)*s⁻¹∈zi g0.1;simp only [inv_inv,Qp,qN,Qx,mul_inv_cancel_left];exact x.2⟩,left_inv:=fun x => Y (by simp [Qp]),right_inv:=fun x => Y (by simp [Qp])}
   _ = c:=ok
 rw [show ∑ q:jJ G,(1-1/(a q:Z))/(yb q:Z)=(1-1/(c:Z))/(yb q1:Z)+∑ q∈univ.erase q1,(1-1/(a q:Z))/(yb q:Z) by rw [show (c:Z)=(a q1:Z) by exact_mod_cast oy.symm,<- Finset.add_sum_erase _ _ (qd q1)]] at yc
 obtain ⟨q2,o6,ha9⟩:=vj q1 a yb m k c hk8 yz (by omega) yc yy (fun q => vS h2 q.out.2) yf
 have y9:a q2∣m:=by
  let : MulAction (zC G q2) (G ⧸ B):={smul:=fun x q => x.1•q,one_smul:=one_smul G,mul_smul:=fun x y => mul_smul x.1 y.1}
  exact jh fun x q hfix => by
   by_contra hne;have ox:x.1≠1:=fun h1 => hne (Y h1);obtain ⟨g,hg⟩:=exists_rep q;rw [<- hg] at hfix
   have hb5:g⁻¹*x.1*g∈B:=by simpa [Qp] using qI.mp hfix.symm
   have hxT:=z1 h2 q2.out.2 x.2 ox
   obtain ⟨s,hs⟩:=yj _ hb5 fun hP => hxT.2 (by rw [<- z7 x.1.1 g.1⁻¹];exact (zN h2 _).mp (by simpa [Qp] using (show (g⁻¹*x.1*g).1*(g⁻¹*x.1*g).1=1 by rw [zL h2 hP,jM,zc h2,z9])))
   have he0:(s*g⁻¹)*x.1*(s*g⁻¹)⁻¹∈jo G:=⟨fun h1 => ox (by simpa [Qp] using congrArg (fun z:G => (s*g⁻¹)⁻¹*z*(s*g⁻¹)) h1),by change E ((s*g⁻¹).1*x.1.1*(s*g⁻¹).1⁻¹) 0 0+E ((s*g⁻¹).1*x.1.1*(s*g⁻¹).1⁻¹) 1 1≠0;rw [z7];exact hxT.2⟩;have oo:=jI h2 y3 he0 (by simpa [Qp] using hs);exact o6 ((out_eq q2).symm.trans (Quotient.sound ⟨s*g⁻¹,by change zi g0.1=zY (s*g⁻¹) (zi (jA G q2));have hxA:zi x.1=zi (jA G q2):=jI h2 q2.out.2 hxT x.2;rw [<- hxA,jE,oo]⟩))
 have ol:c=k-1:=kh hk8 yz hb3 yl y9 oj (yy q2) ha9;have : Fintype C:=oF _;have : Fintype {y:K0 // y≠0}:=oF _;let ψ:C->{y:K0 // y≠0}:=fun u => ⟨⟨u.1.val^2,by simpa using yh u.1 u.2 1 h1K⟩,fun h0 => Kq 2 u.1.ne_zero (congrArg val h0)⟩;have x0:Surjective ψ:=((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨fun u v huv => Y (y7 (congrArg (fun z => z.1.1) huv)),by simp only [<- q0];rw [y8];exact ol⟩).2;intro a0 b0 ha hb
 by_cases ha0:a0=0
 · rw [ha0,Qw];exact K0.zero_mem
 obtain ⟨u,hu⟩:=x0 ⟨⟨a0,ha⟩,fun h0 => ha0 (congrArg val h0)⟩;rw [<- (show u.1.val^2=a0 from congrArg (fun z => z.1.1) hu)];exact yh u.1 u.2 b0 hb
end IrredDickson
lemma jq {P:P2} (hPm:P.Monic) (hPi:Irreducible P):H P=⊤:=by
 have : (sP P).IsMaximal :=q4 hPi;let : Field (R P):=field (sP P);let : Fintype (R P):=@oF (R P) (ji hPm);have h2:(2:R P)=0:=za P
 by_cases hd3:P.natDegree<=3
 · refine ju h2 (H P) (fun y => ?_) (je P)
   obtain ⟨q,rfl⟩:=q5 y;rw [<- z8];refine zO P (q %ₘ P) ?_
   by_cases h0:q %ₘ P=0;· simp [h0]
   · have yb:=qQ q hPm;rw [qD h0,qD hPm.ne_zero] at yb;have hlt':(q %ₘ P).natDegree < P.natDegree:=qj.mp yb;omega
 push Not at hd3
 let K0:AddSubgroup (R P) :=
  {carrier:={y | U h2 y∈H P}
   zero_mem':=by change U h2 0∈H P;rw [z9];exact (H P).one_mem
   add_mem':=fun {a b} ha hb => by change U h2 (a+b)∈H P;rw [<- jM];exact (H P).mul_mem ha hb
   neg_mem':=fun {a} ha => by change U h2 (-a)∈H P;rw [jc h2];exact ha}
 have ye:8<=Nat.card K0:=by
  have : Fintype K0:=oF _;rw [q0]
  let f:(ZMod 2×ZMod 2×ZMod 2)->K0:=fun ⟨a,b,c⟩ =>
   ⟨mk P (C a+C b*X+C c*X^2),zO P _ (by
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (by compute_degree!)))
    exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))⟩
  have h9:fJ f:=fun ⟨a1,b1,c1⟩ ⟨a2,b2,c2⟩ he => by
   obtain ⟨q,hq⟩:=zA.mp (congrArg val he);let d:P2:=C (a1-a2)+C (b1-b2)*X+C (c1-c2)*X^2
   have yc:P∣d:=⟨q,by
    have : d=(C a1+C b1*X+C c1*X^2)-(C a2+C b2*X+C c2*X^2):=by dsimp [d];simp only [QF];ring
    rw [this,hq]⟩
   have hd_deg:d.natDegree<=2 :=(natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))
    ((natDegree_C_mul_le _ _).trans (by compute_degree!)))
   have hz:d=0:=by by_contra hne;have :=QL yc hne;omega
   have h0:=congrArg (fun p:P2 => p.coeff 0) hz;have h1:=congrArg (fun p:P2 => p.coeff 1) hz;have h2':=congrArg (fun p:P2 => p.coeff 2) hz;simp only [d,KC,coeff_C,coeff_C_mul_X,KE,coeff_zero] at h0 h1 h2'
   exact pE (Km.mp (by simpa using h0))
    (pE (Km.mp (by simpa using h1)) (Km.mp (by simpa using h2')))
  simpa using qw f h9
 have ya:(1:R P)∈K0:=jH P;have h7:=vE h2 (H P) (je P) K0 (fun _ => Iff.rfl) ya ye
 have h8:∀ y:R P,y∈K0:=fun y => by
  obtain ⟨p,rfl⟩:=q5 y
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [Qz];exact K0.add_mem ihp ihq
  | monomial n a =>
   rw [<- C_mul_X_pow_eq_monomial,QA,QD]
   have hC:mk P (C a)∈K0:=by
    rcases zy a with rfl | rfl
    · simp [K0.zero_mem]
    · simpa using ya
   have yd:mk P X^n∈K0:=by
    induction n with
    | zero => simpa using ya
    | succ n ihn => rw [Kf];exact h7 _ _ ihn (vd P)
   exact h7 _ _ hC yd
 exact ju h2 (H P) h8 (je P)
section PrimePow
variable {P:P2}
lemma jY {e:ℕ} : (mk (P^e) P)^e=0:=by rw [<- QD,zh]
lemma zZ {e:ℕ} (he:2<=e):(mk (P^e) P)^(2*(e-1))=0:=by rw [<- QD,zh];exact qK P (by omega)
noncomputable def zg (P:P2) (e:ℕ) (he:2<=e) (a b c:R (P^e)):V (R (P^e)) :=
 let p:=mk (P^e) P
 ⟨!![1+p^(e-1)*a,p^(e-1)*b;p^(e-1)*c,1+p^(e-1)*a],by
  have h2:(2:R (P^e))=0:=za (P^e)
  have h7:p^(e-1)*p^(e-1)=0:=by rw [<- Kj,show (e-1)+(e-1)=2*(e-1) by omega];exact zZ he
  simp only [qb,jd h2,qZ,cons_val_zero,cons_val_one]
  have h1:(1+p^(e-1)*a)*(1+p^(e-1)*a)=1:=by
   rw [<- sq,zr h2,one_pow,Kk,<- Ki,
    show (e-1)*2=2*(e-1) by omega,zZ he,Qw,Qt]
  rw [h1]
  have h2':p^(e-1)*b*(p^(e-1)*c)=0:=by
   calc p^(e-1)*b*(p^(e-1)*c)=(p^(e-1)*p^(e-1))*(b*c):=by ring
     _ = 0:=by rw [h7,Qw]
  rw [h2',Qt]⟩
@[simp] lemma v9 {e:ℕ} (he:2<=e) (a b c:R (P^e)) : E (zg P e he a b c)=!![1+mk (P^e) P^(e-1)*a,mk (P^e) P^(e-1)*b;mk (P^e) P^(e-1)*c,1+mk (P^e) P^(e-1)*a]:=rfl
lemma zW {e:ℕ} (he:2<=e) (a1 b1 c1 a2 b2 c2:R (P^e)) : zg P e he a1 b1 c1*zg P e he a2 b2 c2=zg P e he (a1+a2) (b1+b2) (c1+c2):=by
 have h7:mk (P^e) P^(e-1)*mk (P^e) P^(e-1)=0:=by rw [<- Kj,show (e-1)+(e-1)=2*(e-1) by omega];exact zZ he
 set p:=mk (P^e) P^(e-1);refine zn ?_ ?_ ?_ ?_ <;> simp [qU]
 · calc (1+p*a1)*(1+p*a2)+p*b1*(p*c2)
       = 1+p*(a1+a2)+(p*p)*(a1*a2+b1*c2):=by ring
     _ = 1+p*(a1+a2):=by rw [h7,Qw,Qt]
 · calc (1+p*a1)*(p*b2)+p*b1*(1+p*a2)
       = p*(b1+b2)+(p*p)*(a1*b2+b1*a2):=by ring
     _ = p*(b1+b2):=by rw [h7,Qw,Qt]
 · calc p*c1*(1+p*a2)+(1+p*a1)*(p*c2)
       = p*(c1+c2)+(p*p)*(c1*a2+a1*c2):=by ring
     _ = p*(c1+c2):=by rw [h7,Qw,Qt]
 · calc p*c1*(p*b2)+(1+p*a1)*(1+p*a2)
       = 1+p*(a1+a2)+(p*p)*(c1*b2+a1*a2):=by ring
     _ = 1+p*(a1+a2):=by rw [h7,Qw,Qt]
lemma kG {e:ℕ} (he:2<=e):zg P e he 0 0 0=1 :=
 zn (by simp) (by simp) (by simp) (by simp)
lemma jZ {e:ℕ} (he:2<=e) (a b c:R (P^e)) : (zg P e he a b c)⁻¹=zg P e he a b c :=
 (eq_inv_of_mul_eq_one_left (by
  have h2:=za (P^e);rw [zW,zc h2,zc h2,zc h2,kG])).symm
lemma z6 {e:ℕ} (he:2<=e) {a1 b1 c1 a2 b2 c2:R (P^e)} (ha:zb (qC P (by omega)) a1=zb (qC P (by omega)) a2) (hb:zb (qC P (by omega)) b1=zb (qC P (by omega)) b2) (hc:zb (qC P (by omega)) c1=zb (qC P (by omega)) c2) : zg P e he a1 b1 c1=zg P e he a2 b2 c2:=by
 have hm:∀ x y:R (P^e),zb (qC P (by omega)) x=zb (qC P (by omega)) y ->
  mk (P^e) P^(e-1)*x=mk (P^e) P^(e-1)*y:=fun x y hxy => by
  obtain ⟨xp,rfl⟩:=q5 x;obtain ⟨yp,rfl⟩:=q5 y;simp only [zf] at hxy;obtain ⟨q,hq⟩:=zA.mp hxy
  have hd:P^e∣P^(e-1)*(xp-yp):=⟨q,by
   rw [hq,<- Qp,<- Kf,Kz (by omega)]⟩
  have hz:mk (P^e) P^(e-1)*(mk (P^e) xp-mk (P^e) yp)=0:=by rw [<- QF,<- QD,<- QA,zh];exact hd
  exact Km.mp (by rwa [mul_sub] at hz)
 exact zn (by simp [hm _ _ ha]) (by simp [hm _ _ hb]) (by simp [hm _ _ hc]) (by simp [hm _ _ ha])
lemma j0 {e:ℕ} (he:2<=e) (b:R (P^e)) : U (za (P^e)) (mk (P^e) P^(e-1)*b)=zg P e he 0 b 0 :=
 zn (by simp) (by simp) (by simp) (by simp)
lemma vL {e:ℕ} (he:2<=e) (c:R (P^e)) : L (za (P^e)) (mk (P^e) P^(e-1)*c)=zg P e he 0 0 c :=
 zn (by simp) (by simp) (by simp) (by simp)
lemma v5 {e:ℕ} (he:2<=e) (z:R (P^e)) : let h2:=za (P^e);let w:=mk (P^e) P^(e-1)*z
 U h2 1*L h2 w*U h2 1*L h2 w*U h2 w=zg P e he z 0 0:=by
 intro h2 w
 have h9:w*w=0:=by
  have h8:mk (P^e) P^(e-1)*mk (P^e) P^(e-1)=0:=by rw [<- Kj,show (e-1)+(e-1)=2*(e-1) by omega];exact zZ he
  have yf:w*w=(mk (P^e) P^(e-1)*mk (P^e) P^(e-1))*(z*z):=by dsimp [w];ring
  rw [yf,h8,Qw]
 have ha:=zc h2
 have ye:E (U h2 1*L h2 w)=!![1+w,1;w,1]:=by ext i j;fin_cases i <;> fin_cases j <;> simp [qU]
 have ya:(1+w)*(1+w)+1*w=1+w:=by
  have : (1+w)*(1+w)+1*w=1+(w+w)+w+w*w:=by ring
  rw [this,ha w,h9];ring
 have yb:(1+w)*1+1*1=w:=by
  have : (1+w)*1+1*1=(1+1)+w:=by ring
  rw [this,ha 1,Qu]
 have yc:w*(1+w)+1*w=0:=by
  have : w*(1+w)+1*w=(w+w)+w*w:=by ring
  rw [this,ha w,h9,Qt]
 have yd:w*1+1*1=1+w:=by ring
 have h1:E (U h2 1*L h2 w*U h2 1*L h2 w)=!![1+w,w;0,1+w]:=by
  have h8:U h2 1*L h2 w*U h2 1*L h2 w=(U h2 1*L h2 w)*(U h2 1*L h2 w):=by rw [Qp]
  rw [h8,zE,ye];ext i j;fin_cases i <;> fin_cases j
  · simpa [qU,sum_univ_two] using ya
  · simpa [qU,sum_univ_two] using yb
  · simpa [qU,sum_univ_two] using yc
  · simpa [qU,sum_univ_two] using yd
 have h7:(1+w)*w+w=0:=by
  have : (1+w)*w+w=(w+w)+w*w:=by ring
  rw [this,ha w,h9,Qt]
 exact zn
  (by rw [zE,h1,vC,v9];simp [qU,w])
  (by rw [zE,h1,vC,v9];simp [qU,h7])
  (by rw [zE,h1,vC,v9];simp [qU,w])
  (by rw [zE,h1,vC,v9];simp [qU,w])
lemma j6 {e:ℕ} (he:2<=e) (a b c:R (P^e)) : S (za (P^e))*zg P e he a b c*S (za (P^e))=zg P e he a c b :=
 zn (by simp [qU])
  (by simp [qU])
  (by simp [qU])
  (by simp [qU])
lemma jK {e:ℕ} (he:2<=e) (u a b c:R (P^e)) : U (za (P^e)) u*zg P e he a b c*U (za (P^e)) u=zg P e he (a+u*c) (b+u^2*c) c:=by
 have h2:=za (P^e);refine zn ?_ ?_ ?_ ?_ <;> simp [qU]
 · ring
 · have ha:=zc h2 u;have hb:=zc h2 (mk (P^e) P^(e-1)*a*u);linear_combination ha+hb
 · ring
lemma v2 {e:ℕ} (he:2<=e) (v:(R (P^e))ˣ) (a b c:R (P^e)) : D v*zg P e he a b c*(D v)⁻¹=zg P e he a (v.val^2*b) ((v⁻¹).val^2*c):=by
 rw [kb];refine zn ?_ ?_ ?_ ?_ <;> simp [qU]
 · calc v.val*(1+mk (P^e) P^(e-1)*a)*(v⁻¹).val
       = (v.val*(v⁻¹).val)*(1+mk (P^e) P^(e-1)*a):=by ring
     _ = 1+mk (P^e) P^(e-1)*a:=by rw [Units.mul_inv,Qy]
 · ring
 · ring
 · calc (v⁻¹).val*(1+mk (P^e) P^(e-1)*a)*v.val
       = ((v⁻¹).val*v.val)*(1+mk (P^e) P^(e-1)*a):=by ring
     _ = 1+mk (P^e) P^(e-1)*a:=by rw [Units.inv_mul,Qy]
lemma kp {e:ℕ} (he:2<=e) (y a b c:R (P^e)) : L (za (P^e)) y*zg P e he a b c*L (za (P^e)) y=zg P e he (a+y*b) b (c+y^2*b):=by
 have h2:=za (P^e);refine zn ?_ ?_ ?_ ?_ <;> simp [qU]
 · ring
 · have ha:=zc h2 y;have hb:=zc h2 (mk (P^e) P^(e-1)*a*y);linear_combination ha+hb
 · ring
lemma zH {e:ℕ} (he:2<=e) {g h:V (R (P^e))} (hgh:sM (zb (qC P (by omega))) g=sM (zb (qC P (by omega))) h) (a b c:R (P^e)) : g*zg P e he a b c*g⁻¹=h*zg P e he a b c*h⁻¹:=by
 set p:=mk (P^e) P^(e-1)
 have h8:∀ i j,p*E g i j=p*E h i j:=fun i j => by
  have hm:=mE hgh i j;simp only [j8] at hm;obtain ⟨gp,yb⟩:=q5 (E g i j);obtain ⟨hp,yc⟩:=q5 (E h i j);rw [<- yb,<- yc] at hm ⊢;change zb _ (mk (P^e) gp)=zb _ (mk (P^e) hp) at hm;rw [zf,zf] at hm;obtain ⟨q,hq⟩:=zA.mp hm
  have hz:p*(mk (P^e) gp-mk (P^e) hp)=0:=by dsimp [p];rw [<- QF,<- QD,<- QA,zh];exact ⟨q,by rw [hq,<- Qp,<- Kf,Kz (by omega)]⟩
  exact Km.mp (by rwa [mul_sub] at hz)
 have h9:∀ i j,p*E g⁻¹ i j=p*E h⁻¹ i j:=fun i j => by rw [zu (za _) g,zu (za _) h];fin_cases i <;> fin_cases j <;> simp [h8]
 have h1:∀ x:V (R (P^e)),E (x*zg P e he a b c*x⁻¹)=1+p•(E x*!![a,b;c,a]*E x⁻¹):=fun x => by
  have yd:E (zg P e he a b c)=1+p•!![a,b;c,a]:=by ext i j;fin_cases i <;> fin_cases j <;> simp [p,smul_eq_mul]
  rw [zE,zE,yd]
  have h2:E x*(1+p•!![a,b;c,a])*E x⁻¹=E x*E x⁻¹+p•(E x*!![a,b;c,a]*E x⁻¹):=by
   ext i j;simp only [qU,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,sum_univ_two]
   fin_cases i <;> fin_cases j <;> simp only [↓reduceIte,KM,KL] <;> ring
  rw [h2,<- zE,qN,jV]
 refine Y ?_;change E (g*zg P e he a b c*g⁻¹)=E (h*zg P e he a b c*h⁻¹);rw [h1 g,h1 h];congr 1;ext i j
 simp only [Matrix.smul_apply,smul_eq_mul,qU,sum_univ_two,mul_add,add_mul]
 have h7:∀ r s,p*(E g i r*!![a,b;c,a] r s*E g⁻¹ s j)=p*(E h i r*!![a,b;c,a] r s*E h⁻¹ s j):=fun r s => by
  calc p*(E g i r*!![a,b;c,a] r s*E g⁻¹ s j)=(p*E g i r)*!![a,b;c,a] r s*E g⁻¹ s j:=by ring
   _ = (p*E h i r)*!![a,b;c,a] r s*E g⁻¹ s j:=by rw [h8]
   _ = E h i r*!![a,b;c,a] r s*(p*E g⁻¹ s j):=by ring
   _ = E h i r*!![a,b;c,a] r s*(p*E h⁻¹ s j):=by rw [h9]
   _ = p*(E h i r*!![a,b;c,a] r s*E h⁻¹ s j):=by ring
 rw [h7 0 0,h7 1 0,h7 0 1,h7 1 1]
lemma zF {e:ℕ} (he:2<=e) {g:V (R (P^e))} (h1:sM (zb (qK P (by omega:e-1<=e))) g=1) : ∃ a b c:R (P^e),g=zg P e he a b c:=by
 set p:=mk (P^e) P^(e-1)
 have h8:∀ x:R (P^e),zb (qK P (by omega:e-1<=e)) x=0->∃ r:R (P^e),x=p*r:=fun x hx => by obtain ⟨xp,rfl⟩:=q5 x;rw [zf,zh] at hx;obtain ⟨r,hr⟩:=hx;exact ⟨mk (P^e) r,by rw [hr,QA,QD]⟩
 have h7:∀ i j,zb (qK P (by omega:e-1<=e)) (E g i j)=(1:kI (R (P^(e-1)))) i j:=fun i j => mE h1 i j;obtain ⟨a,ha⟩:=h8 (E g 0 0-1) (by rw [QF,QB,h7 0 0];simp);obtain ⟨b,hb⟩:=h8 (E g 0 1) (by simpa using h7 0 1);obtain ⟨c,hc⟩:=h8 (E g 1 0) (by simpa using h7 1 0);obtain ⟨d,hd⟩:=h8 (E g 1 1-1) (by rw [QF,QB,h7 1 1];simp)
 have ya:E g 0 0=1+p*a:=by linear_combination ha
 have yb:E g 1 1=1+p*d:=by linear_combination hd
 have h9:=zx (za (P^e)) g
 have yc:p*p=0:=by dsimp [p];rw [<- Kj,show (e-1)+(e-1)=2*(e-1) by omega];exact zZ he
 rw [ya,hb,hc,yb] at h9
 have yd:p*a+p*d=0:=by
  have hg:p*b*(p*c)=0:=by linear_combination yc*(b*c)
  have hf:p*a*(p*d)=0:=by linear_combination yc*(a*d)
  linear_combination h9-hg-hf
 have yh:p*d=p*a:=by linear_combination yd-zc (za (P^e)) (p*a)
 exact ⟨a,b,c,zn (by simpa [p] using ya) (by simpa [p] using hb) (by simpa [p] using hc) (by simp [p,yb,yh])⟩
lemma j9 {e:ℕ} (he:2<=e) (hprev:H (P^(e-1))=⊤) (hU:∀ z:R (P^e),U (za (P^e)) (mk (P^e) P^(e-1)*z)∈H (P^e)) : H (P^e)=⊤:=by
 rw [eq_top_iff];intro g _;have h8:=zI (qK P (by omega:e-1<=e));rw [hprev] at h8
 obtain ⟨h,hh,ye⟩:sM (zb (qK P (by omega:e-1<=e))) g∈(H (P^e)).map (sM (zb (qK P (by omega:e-1<=e)))):=by rw [h8];trivial
 obtain ⟨a,b,c,yd⟩:=zF he (by rw [QA,QE,ye,qO]:sM (zb (qK P (Nat.sub_le e 1))) (h⁻¹*g)=1);set M:=H (P^e)
 have hL:∀ z,zg P e he 0 0 z∈M:=fun z => by rw [<- vL he z,<- vQ (za _)];exact M.mul_mem (M.mul_mem (je _) (hU z)) (je _)
 have hD:∀ z,zg P e he z 0 0∈M:=fun z => by
  rw [<- v5 he z];have h9:L (za (P^e)) (mk (P^e) P^(e-1)*z)∈M:=by rw [vL he z];exact hL z
  exact M.mul_mem (M.mul_mem (M.mul_mem (M.mul_mem (jH _) h9) (jH _)) h9) (hU z)
 have h7:zg P e he a b c∈H (P^e):=by
  have : zg P e he a b c=zg P e he a 0 0*zg P e he 0 b 0*zg P e he 0 0 c:=by rw [zW,zW];simp
  rw [this];exact (H (P^e)).mul_mem ((H (P^e)).mul_mem (hD a) (by rw [<- j0 he b];exact hU b)) (hL c)
 have : g=h*(h⁻¹*g):=by simp
 rw [this,yd];exact (H (P^e)).mul_mem hh h7
lemma vX {P:P2} {e:ℕ} (he:e≠0) (hPi:Irreducible P)
 {vbar:R P} (hv0:vbar≠0) :
 ∃ vp:R (P^e),IsUnit vp/\zb (qC P he) vp=vbar:=by
 obtain ⟨vp0,h7⟩:=q5 vbar;have h9:¬ P∣vp0:=fun hd => hv0 (by rw [<- h7];exact zh.mpr hd);have h8:IsCoprime vp0 P:=(hPi.coprime_iff_not_dvd.mpr h9).symm;obtain ⟨u,v,yb⟩:=h8.pow_right (n:=e);refine ⟨mk (P^e) vp0,isUnit_iff_exists_inv.mpr ⟨mk (P^e) u,?_⟩,by simp [h7]⟩;have h1:=congrArg (mk (P^e)) yb;have ya:mk (P^e) (P^e)=0:=zh.mpr (KK (P^e));rw [Qz,QA,QA,QB,ya,Qv,Qt] at h1;exact (Qq (mk (P^e) u) (mk (P^e) vp0)).symm.trans h1
lemma z2 {e:ℕ} (hPm:P.Monic) (hPi:Irreducible P) (hd2:2<=P.natDegree) (he:2<=e) (hprev:H (P^(e-1))=⊤) {a b c:R (P^e)} (hx:zg P e he a b c∈H (P^e)) (hoff:zb (qC P (by omega:e≠0)) b≠0\/zb (qC P (by omega:e≠0)) c≠0) : H (P^e)=⊤:=by
 have :(sP P).IsMaximal:=q4 hPi;let : Field (R P):=field (sP P);let : Fintype (R P):=@oF (R P) (ji hPm);have h8:(2:R P)=0:=za P;set π:=zb (qC P (by omega:e≠0));set M:=H (P^e);obtain ⟨a',b',c',yn,yz⟩:∃ a' b' c':R (P^e),zg P e he a' b' c'∈M/\π c'≠0:=hoff.elim (fun hb => ⟨a,c,b,by rw [<- j6 he a b c];exact M.mul_mem (M.mul_mem (je _) hx) (je _),hb⟩) (fun hc => ⟨a,b,c,hx,hc⟩)
 have yi:∀ g:V (R P),∃ h∈M,sM π h=g:=fun g => by have yo:=zI (qC P (by omega:e≠0));rw [jq hPm hPi] at yo;exact (yo ▸ trivial:g∈M.map (sM π))
 have h9:mk P X≠0:=fun h0 => by have :=QL (zh.mp h0) X_ne_zero;rw [QO] at this;omega
 have ya:mk P X≠1:=fun h1 => by
  have yr:(X-1:P2)≠0:=fun hz => by have :=congrArg (fun p:P2 => p.coeff 1) hz;simp [coeff_one] at this
  have :=QL (zA.mp h1) yr
  have :(X-1:P2).natDegree<=1:=by compute_degree!
  omega
 set h7:(R P)ˣ:=mk0 (mk P X) h9
 have ym:h7.val^2+1≠0:=fun hz => ya (zK h8 (by
  have h1:=zc h8 1
  calc h7.val^2=(h7.val^2+1)+1-(1+1):=by ring
   _ = 1:=by rw [hz,h1];ring))
 obtain ⟨hv,yw,yh⟩:=yi (D h7)
 have ye:Surjective (fun y:R P => y^2):=fI.mp fun y1 y2 hy => by linear_combination QI (show (y1+y2)^2=0 by rw [zr h8,hy,zc h8])-zc h8 y2
 refine j9 he hprev fun z => ?_
 rw [j0 he z];obtain ⟨ubar,yt⟩:=ye (π z*((h7.val^2+1)*π c')⁻¹);obtain ⟨up,yl⟩:=q5 ubar;obtain ⟨hu,yv,yg⟩:=yi (U h8 ubar)
 have h1:hu*zg P e he a' b' c'*hu⁻¹*(zg P e he a' b' c')⁻¹=zg P e he (mk (P^e) up*c') (mk (P^e) up^2*c') 0:=by rw [zH he (by rw [yg,jp,zf,yl]:sM π hu=sM π (U (za _) (mk (P^e) up))),vk,jK,jZ,zW];exact z6 he (by simp only [Qz,QA,zf,yl];rw [add_right_comm,zc h8,Qu]) (by simp only [Qz,QA,QD,zf,yl];rw [add_right_comm,zc h8,Qu]) (by simp only [Qz,QC];exact zc h8 _)
 have yb:zg P e he (mk (P^e) up*c') (mk (P^e) up^2*c') 0∈M:=h1 ▸ M.mul_mem (M.mul_mem (M.mul_mem yv yn) (M.inv_mem yv)) (M.inv_mem yn);obtain ⟨vp,⟨vunit,yd⟩,yc⟩:=vX (by omega:e≠0) hPi h9
 have h2:hv*zg P e he (mk (P^e) up*c') (mk (P^e) up^2*c') 0*hv⁻¹*(zg P e he (mk (P^e) up*c') (mk (P^e) up^2*c') 0)⁻¹=zg P e he 0 z 0:=by
  have yk:sM π hv=sM π (D vunit):=by rw [yh,kk];congr 1;exact Units.ext (by change h7.val=π vunit.val;rw [yd];exact yc.symm)
  rw [zH he yk,v2,jZ,zW];refine z6 he (by simp [zc h8]) ?_ (by simp)
  simp only [Qz,QA,QD,zf,yl];rw [show zb (qC P (by omega:e≠0)) vunit.val=h7.val by rw [yd];exact yc]
  calc h7.val^2*(ubar^2*π c')+ubar^2*π c'=ubar^2*((h7.val^2+1)*π c'):=by ring
   _ = (π z*((h7.val^2+1)*π c')⁻¹)*((h7.val^2+1)*π c'):=by rw [show ubar^2=π z*((h7.val^2+1)*π c')⁻¹ from yt]
   _ = π z:=by rw [Qp,inv_mul_cancel₀ (Kp ym yz),Qx]
 exact h2 ▸ M.mul_mem (M.mul_mem (M.mul_mem yw yb) (M.inv_mem yw)) (M.inv_mem yb)
lemma v3 {e:ℕ} (hPm:P.Monic) (hd1:P.natDegree=1) (he:2<=e) (hU1:U (za (P^e)) (mk (P^e) P^(e-1))∈H (P^e)) : ∀ z:R (P^e),U (za (P^e)) (mk (P^e) P^(e-1)*z)∈H (P^e):=by
 intro z;obtain ⟨zp,rfl⟩:=q5 z
 have h9:mk (P^e) P^(e-1)*mk (P^e) zp =
  mk (P^e) P^(e-1)*mk (P^e) (zp %ₘ P):=by
  have hq:zp %ₘ P+P*(zp /ₘ P)=zp:=qF zp P
  have : mk (P^e) zp=mk (P^e) (zp %ₘ P)+mk (P^e) P*mk (P^e) (zp /ₘ P):=by rw [<- QA,<- Qz,hq]
  rw [this,mul_add,<- Qp,<- Kf,Kz (by omega),jY,Qw,Qt]
 rw [h9]
 have h7:zp %ₘ P=C ((zp %ₘ P).coeff 0):=by
  ext n;cases n with
  | zero => simp
  | succ n =>
   rw [coeff_C_succ]
   by_cases h0:zp %ₘ P=0;· simp [h0]
   · have h8:=qQ zp hPm;rw [qD h0,qD hPm.ne_zero,hd1] at h8;exact qp (lt_of_lt_of_le (qj.mp h8) (by omega))
 rw [h7];have hc:(zp %ₘ P).coeff 0=0\/(zp %ₘ P).coeff 0=1:=zy _
 rcases hc with h0 | h1
 · simp [h0,z9,(H (P^e)).one_mem]
 · simpa [h1] using hU1
lemma ke {P:P2} {a0 b0 c0:R (P^3)} {u:(R (P^3))ˣ} (hu_inv:(u⁻¹).val=1+mk (P^3) P+mk (P^3) P^2)
 {h:V (R (P^3))} (hh_eq:h=zg P 3 (by omega) a0 b0 c0*D u)
 (y:R (P^3)) :
 h*L (za (P^3)) y*h⁻¹*L (za (P^3)) y =
 zg P 3 (by omega) (y*b0) 0 (y*(1+y*b0)):=by
 have h7:(2:R (P^3))=0:=za (P^3);have h9:(2:R P)=0:=za P;set p:R (P^3):=mk (P^3) P;set K:=zg P 3 (by omega) a0 b0 c0;set Ly:=L h7 y
 have yb:D u*Ly*(D u)⁻¹*Ly=zg P 3 (by omega) 0 0 y:=by
  rw [kd,kA]
  have yd:(p^2)^2=0:=by
   have : (p^2)^2=p^3*p:=by ring
   rw [this,jY,Qw]
  have h1:(1+p+p^2)^2=1+p^2:=by rw [zr h7,zr h7,one_pow,yd,Qt]
  have ye:(u⁻¹).val^2*y+y=p^2*y:=by rw [hu_inv,h1,add_mul,Qy,Qs y,Qr,zc h7,Qt]
  rw [ye,vL (by omega) y]
 have yc:Ly*Ly=1:=by rw [kA,zc h7,kw]
 have h8:h⁻¹=(D u)⁻¹*K:=by rw [hh_eq,_root_.mul_inv_rev,jZ]
 calc h*Ly*h⁻¹*Ly
     = K*(D u*Ly*(D u)⁻¹)*K*Ly:=by rw [h8,hh_eq];simp only [Qp]
   _ = K*((D u*Ly*(D u)⁻¹*Ly)*Ly)*K*Ly:=by rw [Qp (D u*Ly*(D u)⁻¹) Ly Ly,yc,Qx]
   _ = K*(zg P 3 (by omega) 0 0 y*Ly)*K*Ly:=by rw [yb]
   _ = (K*zg P 3 (by omega) 0 0 y)*(Ly*K*Ly):=by simp only [Qp]
   _ = zg P 3 (by omega) (y*b0) 0 (y*(1+y*b0)):=by
       let π:=zb (qC P (by omega:3≠0));rw [kp,zW,zW];refine z6 (by omega) ?_ ?_ ?_
       · simp only [Qz,QA,QC];change (π a0+0)+(π a0+π y*π b0)=π y*π b0;rw [Qt,<- Qr,zc h9,Qu]
       · simp only [Qz,QC,Qt];exact zc h9 _
       · simp only [Qz,QA,QB,QD];change (π c0+π y)+(π c0+π y^2*π b0)=π y*(1+π y*π b0)
         have ya:(π c0+π y)+(π c0+π y^2*π b0) =
             (π c0+π c0)+(π y+π y^2*π b0):=by ring
         rw [ya,zc h9,Qu];ring
lemma vx (hPm:P.Monic) (hPi:Irreducible P) (hd2:2<=P.natDegree) (hprev:H (P^2)=⊤) : H (P^3)=⊤:=by
 have :(sP P).IsMaximal:=q4 hPi;let : Field (R P):=field (sP P);have yd:(2:R P)=0:=za P;have yb:(2:R (P^3))=0:=za (P^3);set p:R (P^3):=mk (P^3) P;set π:=zb (qC P (by omega:3≠0));let π23:=zb (qK P (by omega:2<=3))
 have h8:(1+p)*(1+p+p^2)=1:=by calc (1+p)*(1+p+p^2)=1+(p+p)+(p^2+p^2)+p^3:=by ring
  _ = 1:=by rw [zc yb,zc yb,show p^3=0 from jY];simp
 let u:(R (P^3))ˣ:=⟨1+p,1+p+p^2,h8,(Qq (1+p+p^2) (1+p)).trans h8⟩;have ya:=zI (qK P (by omega:2<=3));rw [hprev] at ya;obtain ⟨h,hh,yg⟩:sM π23 (D u)∈(H (P^3)).map (sM π23):=ya ▸ trivial
 obtain ⟨a0,b0,c0,yf⟩:=zF (by omega:2<=3) (by rw [QA,QE,yg,qN]:sM π23 (h*(D u)⁻¹)=1);have yc:h=zg P 3 (by omega) a0 b0 c0*D u:=by rw [<- yf];simp
 have h7:∀ y:R (P^3),L yb y∈H (P^3)->zg P 3 (by omega) (y*b0) 0 (y*(1+y*b0))∈H (P^3):=fun y hLy => (ke rfl yc y) ▸ (H (P^3)).mul_mem ((H (P^3)).mul_mem ((H (P^3)).mul_mem hh hLy) ((H (P^3)).inv_mem hh)) hLy
 by_cases hb1:1+π b0=0
 · refine z2 hPm hPi hd2 (by omega) hprev (h7 (mk (P^3) X) (jW _ X (by simp))) (Or.inr ?_)
   rw [QA,Qz,QB,QA,show zb (qC P (by omega:3≠0)) b0=π b0 from rfl,show π b0=1 by linear_combination hb1-zc yd 1,Qx,zf]
   exact Kp (fun h0 => by have :=QL (zh.mp h0) X_ne_zero;rw [QO] at this;omega) (fun h1 => by have yj:(X-1:P2)≠0:=(fun hz => by have :=congrArg (fun p:P2 => p.coeff 1) hz;simp [coeff_one] at this);have hdg:(X-1:P2).natDegree<=1:=(by compute_degree!);have :=QL (zA.mp (by linear_combination h1-zc yd 1:mk P X=1)) yj;omega)
 · exact z2 hPm hPi hd2 (by omega) hprev (h7 1 (by rw [<- QB (mk (P^3))];exact jW _ 1 (by simp))) (Or.inr (by simpa using hb1))
lemma v4 {P:P2} {a b c:R (P^2)} {u:(R (P^2))ˣ} (t:R (P^2)) : (zg P 2 (by omega) a b c*D u)*U (za (P^2)) 1*(zg P 2 (by omega) a b c*D u)⁻¹*(U (za (P^2)) (u.val^2+mk (P^2) P*t))⁻¹=zg P 2 (by omega) (u.val^2*c) (u.val^4*c+t) 0:=by
 have h7:(2:R (P^2))=0:=za (P^2);have h8:(2:R P)=0:=za P;set w:=u.val^2;set K:=zg P 2 (by omega) a b c;rw [_root_.mul_inv_rev,jZ]
 have ya:K*D u*U h7 1*((D u)⁻¹*K)=K*(D u*U h7 1*(D u)⁻¹)*K:=by simp only [Qp]
 rw [ya,kc,Qx,vk,<- jM]
 have h9:K*U h7 w*K=zg P 2 (by omega) (w*c) (w^2*c) 0*U h7 w:=by
  have yb:K*U h7 w*K=(K*(U h7 w*K*U h7 w))*U h7 w:=by simp [Qp,jM,zc h7,z9]
  rw [yb,jK,zW];congr 1;refine z6 (by omega) ?_ ?_ ?_
  · simp only [Qz,QA];rw [<- Qr,zc h8,Qu]
  · simp only [Qz,QA,QD];rw [<- Qr,zc h8,Qu]
  · simp only [Qz,QC];exact zc h8 _
 rw [show K*U h7 w*K*(U h7 w*U h7 (mk (P^2) P*t)) =(K*U h7 w*K)*(U h7 w*U h7 (mk (P^2) P*t)) from rfl,h9,Qp,
  show U h7 w*(U h7 w*U h7 (mk (P^2) P*t))=U h7 (mk (P^2) P*t) by rw [<- Qp,jM,zc h7,z9,Qy],
  show mk (P^2) P*t=mk (P^2) P^(2-1)*t by simp,j0 (by omega) t,zW]
 exact z6 (by omega) (by simp) (by simp [w,Kf,Qp]) (by simp)
lemma ko {P:P2} (hPm:P.Monic) (hPi:Irreducible P) (hd2:2<=P.natDegree) : ∃ (u:(R (P^2))ˣ) (sX α:R (P^2)) (ub:R P),let π:=zb (qC P (by omega:2≠0))
 u.val^2=sX/\mk (P^2) X=sX+mk (P^2) P*α/\π sX=mk P X/\π u.val=ub/\ub^2=mk P X/\ub≠0/\mk P X≠0/\mk P X≠1/\π α≠0:=by
 have :(sP P).IsMaximal:=q4 hPi;let : Field (R P):=field (sP P);let : Fintype (R P):=@oF (R P) (ji hPm);have h8:(2:R P)=0:=za P;have yn:(2:R (P^2))=0:=za (P^2);set q:=Fintype.card (R P)
 have yb:mk P X≠0:=fun h0 => by have :=QL (zh.mp h0) X_ne_zero;rw [QO] at this;omega
 have yh:mk P X≠1:=fun h1 => by
  have yr:(X-1:P2)≠0:=fun hz => by have :=congrArg (fun p:P2 => p.coeff 1) hz;simp [coeff_one] at this
  have :=QL (zA.mp h1) yr
  have :(X-1:P2).natDegree<=1:=by compute_degree!
  omega
 have hq_ge4:4<=q:=by
  have ym:(1:R P)+1=0:=zc h8 1;have yi:mk P (X+1)≠0/\mk P (X+1)≠1/\mk P (X+1)≠mk P X:=⟨fun h => yh (by rw [Qz,QB] at h;linear_combination h-ym),fun h => yb (by rw [Qz,QB] at h;linear_combination h),fun h => KL (α:=R P) (by rw [Qz,QB] at h;linear_combination h)⟩
  have yo:({0,1,mk P X,mk P (X+1)}:Finset (R P)).card=4:=by
   rw [K0,K0,K0,K1]
   · exact Finset.notMem_singleton.mpr yi.2.2.symm
   · simp only [K2,Finset.mem_singleton,not_or];exact ⟨yh.symm,yi.2.1.symm⟩
   · simp only [K2,Finset.mem_singleton,not_or];exact ⟨KM,yb.symm,yi.1.symm⟩
  exact yo ▸ K6 _
 have x0:CharP (R P) 2:=⟨fun n => ⟨fun hn => by
  by_contra hnd
  have h1:(n:R P)=(n % 2:ℕ):=by have yq:=Nat.div_add_mod n 2;conv_lhs => rw [<- yq,Nat.cast_add,Ku,show ((2:ℕ):R P)=0 from h8,Qw,Qu]
  rw [show n % 2=1 by omega] at h1;simp [h1] at hn,fun ⟨t,ht⟩ => by rw [ht,Ku,show ((2:ℕ):R P)=0 from h8,Qw]⟩⟩
 obtain ⟨d,hd⟩:=FiniteField.card (R P) 2;have h7:q=2^(d:ℕ):=by exact_mod_cast hd.2
 have yf:2∣q:=h7 ▸ qC 2 (by
  by_contra h0;have :q=1:=by rw [h7,h0,Kg]
  omega)
 have yk:∀ (n:ℕ) (x y:R (P^2)),(x+y)^(2^n)=x^(2^n)+y^(2^n):=fun n => by
  induction n with | zero => intro x y;simp | succ k ihk => intro x y;have hs:∀ z:R (P^2),z^(2^(k+1))=(z^(2^k))^2:=fun z => (congrArg (z^·) (Kf 2 k)).trans (Ki z (2^k) 2);rw [hs,ihk,zr yn,<- hs,<- hs]
 have yt:∀ x y:R (P^2),(x+y)^q=x^q+y^q:=h7 ▸ yk d;set π:=zb (qC P (by omega:2≠0))
 have yc:∀ x y:R (P^2),π x=π y->x^q=y^q:=fun x y hxy => by
  obtain ⟨xp,rfl⟩:=q5 x;obtain ⟨yp,rfl⟩:=q5 y;obtain ⟨r,hr⟩:=zA.mp (by simpa [π,zf] using hxy)
  have hxp:mk (P^2) xp=mk (P^2) yp+mk (P^2) P*mk (P^2) r:=by
   have h:=congrArg (mk (P^2)) (show xp=yp+P*r by linear_combination hr)
   simpa [Qz,QA] using h
  rw [hxp,yt,Kk,show mk (P^2) P^q=0 by rw [<- QD,zh];exact qK P (by omega),Qw,Qt]
 have ye:∀ z:R P,z^q=z:=fun z => FiniteField.pow_card z
 obtain ⟨ub,ya⟩:=fI.mp (fun (y1 y2:R P) (hy:y1^2=y2^2) => by linear_combination QI (show (y1+y2)^2=0 by rw [zr h8,hy,zc h8])-zc h8 y2) (mk P X)
 have yd:ub≠0:=by rintro rfl;simp at ya;exact yb ya.symm
 obtain ⟨up,yg⟩:=q5 ub;obtain ⟨vp,yv⟩:=q5 ub⁻¹;set uv:R (P^2):=mk (P^2) up^q;set vv:R (P^2):=mk (P^2) vp^q
 have yl:uv*vv=1:=by rw [<- Kk,show (1:R (P^2))=1^q by simp];exact yc _ _ (by simp [π,yg,yv,mul_inv_cancel₀ yd])
 let u:(R (P^2))ˣ:=⟨uv,vv,yl,Qq vv _ ▸ yl⟩;set sX:R (P^2):=mk (P^2) X^q
 have yu:u.val^2=sX:=by change (mk (P^2) up^q)^2=mk (P^2) X^q;rw [<- Ki,Qq q 2,Ki];exact yc _ _ (by simp [π,yg,ya])
 obtain ⟨αp,hαp⟩:=(show P∣X-X^q by rw [<- zh,QF,QD,ye,Kn]);set α:R (P^2):=mk (P^2) αp
 have hα0:π α≠0:=fun h0 => by
  obtain ⟨Q,hQ⟩:=zh.mp (by simpa [π,α] using h0)
  have h9:=congrArg Polynomial.derivative (show X-X^q=P^2*Q by rw [hαp,hQ];ring)
  rw [derivative_sub,derivative_X,derivative_X_pow,show (q:ZMod 2)=0 by rcases yf with ⟨t,ht⟩;rw [ht,Ku,ZMod.natCast_self,Qw],derivative_mul,derivative_pow,show ((2:ℕ):ZMod 2)=0 from ZMod.natCast_self 2] at h9
  simp at h9;have hpu:IsUnit P:=QJ ⟨P*Polynomial.derivative Q,by rw [h9];ring⟩;exact hPi.not_isUnit hpu
 have yj:mk (P^2) X=sX+mk (P^2) P*α:=by
  have h:=congrArg (mk (P^2)) (show X=X^q+P*αp by linear_combination hαp)
  simpa [Qz,QA,QD,sX] using h
 exact ⟨u,sX,α,ub,yu,yj,by simp [π,sX,ye],by simp [π,u,uv,yg,ye],ya,yd,yb,yh,hα0⟩
lemma vM {P:P2} (hPm:P.Monic) (hPi:Irreducible P) (hd2:2<=P.natDegree) (hprev:H (P^(2-1))=⊤) : H (P^2)=⊤:=by
 have :(sP P).IsMaximal:=q4 hPi;let : Field (R P):=field (sP P);have yg:(2:R P)=0:=za P;have yh:(2:R (P^2))=0:=za (P^2);set π:=zb (qC P (by omega:2≠0));set M:=H (P^2);obtain ⟨u,sX,α,ub,yb,h9,yr,ys,yu,hub0,yf,yv,hα0⟩:=ko hPm hPi hd2
 obtain ⟨g,hg,ym⟩:sM π (D u)∈M.map (sM π):=by have ya:=zI (qC P (by omega:2≠0));rw [jq hPm hPi] at ya;exact (ya ▸ trivial:sM π (D u)∈M.map (sM π))
 have yc:sM (zb (qK P (by omega:2-1<=2))) (g*(D u)⁻¹)=1:=by
  have h1:sM π (g*(D u)⁻¹)=1:=by rw [QA,QE,ym,qN]
  ext i j;have h7:=mE h1 i j;change zb (qK P (by omega:2-1<=2)) (E (g*(D u)⁻¹) i j)=(1:kI (R (P^(2-1)))) i j;change zb (qC P (by omega:2≠0)) (E (g*(D u)⁻¹) i j)=(1:kI (R P)) i j at h7;obtain ⟨xp,yw⟩:=q5 (E (g*(D u)⁻¹) i j);rw [<- yw] at h7 ⊢;rw [zf] at h7 ⊢
  fin_cases i <;> fin_cases j
  · simpa [QB] using zA.mpr (show P^(2-1)∣xp-1 by simpa using zA.mp (by simpa [QB] using h7))
  · exact zh.mpr (show P^(2-1)∣xp by simpa using zh.mp (by simpa using h7))
  · exact zh.mpr (show P^(2-1)∣xp by simpa using zh.mp (by simpa using h7))
  · simpa [QB] using zA.mpr (show P^(2-1)∣xp-1 by simpa using zA.mp (by simpa [QB] using h7))
 obtain ⟨a,b,c,yl⟩:=zF (by omega:2<=2) yc;have h8:g=zg P 2 (by omega) a b c*D u:=by rw [<- yl];simp
 have yn:zg P 2 (by omega) (sX*c) (sX^2*c+α) 0∈M:=by
  have h:=v4 (a:=a) (b:=b) (c:=c) (u:=u) α;rw [<- h8,yb,show u.val^4=sX^2 by rw [show u.val^4=(u.val^2)^2 by ring,yb],<- h9] at h
  exact h ▸ M.mul_mem (M.mul_mem (M.mul_mem hg (jH _)) (M.inv_mem hg)) (M.inv_mem (vd _))
 set c':R (P^2):=c+(u⁻¹).val^2*c
 have yo:zg P 2 (by omega) (sX^2*c') (sX^4*c') 0∈M:=by
  have yk:g*g=zg P 2 (by omega) (a+a) (b+u.val^2*b) c'*D (u*u):=by rw [h8,Qp (zg P 2 _ a b c),<- Qp (D u),show D u*zg P 2 (by omega) a b c=zg P 2 (by omega) a (u.val^2*b) ((u⁻¹).val^2*c)*D u by rw [<- v2 (by omega) u a b c];simp [Qp]];simp only [<- Qp];rw [zW,Qp,kB]
  have yi:mk (P^2) (X^2)=sX^2:=by rw [QD,h9,zr yh,Kk,show mk (P^2) P^2=0 from jY,Qw,Qt]
  have ye:(u*u).val^2=sX^2:=by change (u.val*u.val)^2=sX^2;rw [<- sq,pow_right_comm,yb]
  have h:=v4 (a:=a+a) (b:=b+u.val^2*b) (c:=c') (u:=u*u) 0;rw [<- yk,show (u*u).val^4=sX^4 by rw [show (u*u).val^4=((u*u).val^2)^2 by ring,ye];ring,ye,Qv,Qt,Qt] at h
  exact h ▸ M.mul_mem (M.mul_mem (M.mul_mem (M.mul_mem hg hg) (jH _)) (M.inv_mem (M.mul_mem hg hg))) (M.inv_mem (yi ▸ kl _))
 by_cases hc0:π c=0
 · exact z2 hPm hPi hd2 (by omega) hprev yn (Or.inl (by change π (sX^2*c+α)≠0;simp only [Qz,QA,QD,hc0,Qv,Qu];exact hα0))
 · refine z2 hPm hPi hd2 (by omega) hprev yo (Or.inl ?_)
   have yd:π (u⁻¹).val=ub⁻¹:=(inv_eq_of_mul_eq_one_right (by rw [<- ys,<- QA,Units.mul_inv,QB])).symm
   rw [QA,QD,yr,show π c'=(1+(mk P X)⁻¹)*π c by change π (c+(u⁻¹).val^2*c)=_;rw [Qz,QA,QD,yd,inv_pow,show ub^2=mk P X from yu];ring]
   exact Kp (Kq 4 yf) (Kp (fun hz => yv (by
    have hi:(mk P X)⁻¹=1:=by linear_combination hz-zc yg 1
    calc mk P X=mk P X*1:=(Qx _).symm
     _ = mk P X*(mk P X)⁻¹:=by rw [hi]
     _ = 1:=mul_inv_cancel₀ yf)) hc0)
lemma v6 (hPm:P.Monic) (hPi:Irreducible P) (e:ℕ) (he:1<=e) : H (P^e)=⊤:=by
 induction e with
 | zero => omega
 | succ n ih =>
  cases n with
  | zero => rw [pow_one];exact jq hPm hPi
  | succ m =>
   have h7:2<=m+2:=by omega
   have h8:H (P^(m+2-1))=⊤:=by simpa using ih (by omega)
   have hp1:1<=P.natDegree:=by by_contra h0;push Not at h0;exact hPi.not_isUnit (eq_one_of_monic_natDegree_zero hPm (by omega) ▸ isUnit_one)
   by_cases he4:4<=m+2
   · set e':=m+2;set M:=H (P^e');set p:R (P^e'):=mk (P^e') P;set v:R (P^e'):=∑ j∈range e',p^j;let π:=zb (qC P (by omega:e'≠0));let φ:=zb (qK P (by omega:e'-1<=e'));let L3:=L (za (P^e')) (p^(e'-3))
     have yr:(1+p)*v=1:=by
      have yd:∀ n:ℕ,(1+p)*∑ j∈range n,p^j=1+p^n:=fun n => by
       induction n with
       | zero => simp [zc (za (P^e'))]
       | succ k ihk => rw [sum_range_succ,mul_add,ihk,add_mul,Qy,<- pow_succ'];linear_combination zc (za (P^e')) (p^k)
      rw [yd e',jY,Qt]
     let u:(R (P^e'))ˣ:=⟨1+p,v,yr,Qq v _ ▸ yr⟩;have yh:=zI (qK P (by omega:e'-1<=e'));rw [h8] at yh;obtain ⟨ye,yl,y5⟩:sM φ (D u)∈M.map (sM φ):=yh ▸ trivial;obtain ⟨yc,yk,y4⟩:sM φ L3∈M.map (sM φ):=yh ▸ trivial;obtain ⟨a1,b1,c1,ys⟩:=zF h7 (by rw [QA,QE,y5,qN]:sM φ (ye*(D u)⁻¹)=1);obtain ⟨a2,b2,c2,yq⟩:=zF h7 (by rw [QA,QE,y4,qN]:sM φ (yc*L3⁻¹)=1)
     have x0:π v=1:=by rw [show v=∑ j∈range e',p^j from rfl,map_sum,qP 0 (fun j _ hj => by rw [QD,show π p=0 by simp [π,p],zero_pow hj]) (fun h => absurd (qe.mpr (by omega)) h)];simp
     have yf:sM π (D u)=1:=by rw [kk];exact zn (by simp [u,p,π]) (by simp) (by simp) (by simp [u,x0])
     have yi:sM π L3=1:=by rw [kD,QD,show π p=0 by simp [π,p],zero_pow (by omega),kw]
     have yg:ye*yc*ye⁻¹*yc⁻¹=zg P e' h7 0 0 1:=by
      set k1:=zg P e' h7 a1 b1 c1;set k2:=zg P e' h7 a2 b2 c2;set gg:=D u
      have yz:ye=k1*gg:=by rw [<- ys];simp
      have yw:yc=k2*L3:=by rw [<- yq];simp
      have hc1:∀ a b c,Commute (zg P e' h7 a b c) gg:=fun a b c => by have h:=zH h7 (by rw [yf];simp:sM π gg=sM π 1) a b c;change zg P e' h7 a b c*gg=gg*zg P e' h7 a b c;simpa [Qp] using (congrArg (·*gg) h).symm
      have hc2:∀ a b c,Commute (zg P e' h7 a b c) L3:=fun a b c => by have h:=zH h7 (by rw [yi];simp:sM π L3=sM π 1) a b c;change zg P e' h7 a b c*L3=L3*zg P e' h7 a b c;simpa [Qp] using (congrArg (·*L3) h).symm
      have yt:=hc1 a1 b1 c1;have yn:=hc1 a2 b2 c2;have ym:=hc2 a1 b1 c1;have yu:=hc2 a2 b2 c2
      have y0:Commute k1 k2:=by change k1*k2=k2*k1;simp only [k1,k2,zW,Qs]
      have yb:Commute (k1⁻¹*k2⁻¹) (gg*L3*gg⁻¹*L3⁻¹):=
       (((yt.inv_left.mul_right ym.inv_left).mul_right yt.inv_left.inv_right).mul_right ym.inv_left.inv_right).mul_left
        (((yn.inv_left.mul_right yu.inv_left).mul_right yn.inv_left.inv_right).mul_right yu.inv_left.inv_right)
      have yo:ye*yc*ye⁻¹*yc⁻¹=gg*L3*gg⁻¹*L3⁻¹:=by
       rw [yz,yw,_root_.mul_inv_rev,_root_.mul_inv_rev]
       calc (k1*gg)*(k2*L3)*(gg⁻¹*k1⁻¹)*(L3⁻¹*k2⁻¹)=k1*(gg*k2)*L3*gg⁻¹*(k1⁻¹*L3⁻¹)*k2⁻¹:=by simp only [Qp]
        _ = k1*(k2*gg)*L3*gg⁻¹*(L3⁻¹*k1⁻¹)*k2⁻¹:=by rw [yn.symm.eq,ym.inv_left.inv_right.eq]
        _ = (k1*k2)*(gg*L3*gg⁻¹*L3⁻¹)*(k1⁻¹*k2⁻¹):=by simp only [Qp]
        _ = (k1*k2)*(k1⁻¹*k2⁻¹)*(gg*L3*gg⁻¹*L3⁻¹):=by rw [Qp,yb.symm.eq,<- Qp]
        _ = gg*L3*gg⁻¹*L3⁻¹:=by rw [show k1*k2*(k1⁻¹*k2⁻¹)=1 by rw [y0.inv_left.inv_right.eq,Qp k1,mul_inv_cancel_left,qN],Qy]
      rw [yo,kd,kM,kA]
      have oa:p^(e'-3)*(v^2+1)=p^(e'-1):=by
       have h1':(1+p^2)*v^2=1:=by rw [<- show (1+p)^2=1+p^2 by simpa using zr (za (P^e')) 1 p,<- Kk,yr,one_pow]
       have h2':v^2+1=p^2*v^2:=by linear_combination zc (za (P^e')) (v^2)-h1'
       have h3':p^(e'-1)*v^2=p^(e'-1):=by
        have h9:π (v^2)=1:=by rw [QD,x0,one_pow]
        obtain ⟨vp,ob⟩:=q5 (v^2);rw [<- ob] at h9 ⊢;rw [zf] at h9;obtain ⟨q',y8⟩:=zA.mp h9
        have hz:p^(e'-1)*(mk (P^e') vp-1)=0:=by rw [<- QB (mk (P^e')),<- QF,<- QD,<- QA,zh];exact ⟨q',by rw [y8,<- Qp,<- Kf,Kz (by omega)]⟩
        exact Km.mp (by rwa [mul_sub,Qx] at hz)
       calc p^(e'-3)*(v^2+1)=p^(e'-3)*(p^2*v^2):=by rw [h2']
        _ = p^(e'-3+2)*v^2:=by rw [<- Qp,<- Kj]
        _ = p^(e'-1):=by rw [show e'-3+2=e'-1 by omega,h3']
      rw [show (u⁻¹).val=v from rfl,show v^2*p^(e'-3)+p^(e'-3)=p^(e'-1)*1 by rw [Qx,<- oa];ring,vL h7 1]
     have ya:zg P e' h7 0 0 1∈M:=yg ▸ M.mul_mem (M.mul_mem (M.mul_mem yl yk) (M.inv_mem yl)) (M.inv_mem yk)
     by_cases hd1:P.natDegree=1
     · refine j9 h7 h8 (v3 hPm hd1 h7 ?_)
       rw [show mk (P^e') P^(e'-1)=mk (P^e') P^(e'-1)*1 by ring,j0 h7 1,<- j6 h7 0 0 1]
       exact M.mul_mem (M.mul_mem (je _) ya) (je _)
     · exact z2 hPm hPi (by omega) h7 h8 ya (Or.inr (by have :(sP P).IsMaximal:=q4 hPi;let : Nontrivial (R P):=(field (sP P)).toNontrivial;simp))
   by_cases hd1:P.natDegree=1
   · refine j9 h7 h8 (v3 hPm hd1 h7 ?_);rw [<- QD];exact zO (P^(m+2)) (P^(m+2-1)) (by rw [QN,hd1];omega)
   · by_cases he_eq2:m+2=2
     · have y6:m=0:=by omega
       subst y6;exact vM hPm hPi (by omega) h8
     · have y7:m=1:=by omega
       subst y7;exact vx hPm hPi (by omega) h8
end PrimePow
section Stage12
lemma jy {P Q:P2} (hPm:P.Monic) (hQm:Q.Monic) (hQi:Irreducible Q) (hPQ:P∣Q) (hPnu:¬ IsUnit P):P=Q:=by
 obtain ⟨r,hr⟩:=hPQ;have h9:IsUnit r:=(hQi.isUnit_or_isUnit hr).resolve_left hPnu
 have h8:r.Monic:=by have h7:=congrArg Polynomial.leadingCoeff hr;rw [hQm.leadingCoeff,leadingCoeff_mul,hPm.leadingCoeff,Qy] at h7;exact h7.symm
 rw [hr,eq_one_of_monic_natDegree_zero h8 (natDegree_eq_zero_of_isUnit h9),Qx]
lemma zG {m1 m2 m3:P2} (h12:m1∣m2) (h23:m2∣m3) (x:R m3) : zb h12 (zb h23 x)=zb (h12.trans h23) x:=by
 obtain ⟨p,rfl⟩:=q5 x
 exact (congrArg (zb h12) (zf h23 p)).trans
  ((zf h12 p).trans (zf (h12.trans h23) p).symm)
lemma vN {F:Type*} [Field F] (h2:(2:F)=0) {g:V F} (hU:g*U h2 1=U h2 1*g) (hS:g*S h2=S h2*g):g=1:=by
 have h8:=mE hU 0 0;have h9:=mE hU 0 1;simp only [zE,vC,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,Qv,Qx,Qy,Qt] at h8 h9
 have hc:E g 1 0=0:=by have :=zc h2 (E g 0 0);linear_combination -h8
 have yb:E g 0 0=E g 1 1:=by have :=zc h2 (E g 0 1);linear_combination h9
 have h7:=mE hS 0 0;simp only [zE,kC,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,Qv,Qw,Qx,Qt,Qu,hc] at h7;have hb:E g 0 1=0:=h7
 have yc:E g 0 0^2=1:=by have hd:=zx h2 g;rw [hc,hb,Qv,Qt,<- yb,<- sq] at hd;exact hd
 have ya:E g 0 0=1:=zK h2 yc;exact zn ya hb hc (yb.symm.trans ya)
lemma kq {F:Type*} [Field F] (h2:(2:F)=0) {g:V F} (hU:g*U h2 1=U h2 1*g):g=U h2 (E g 0 1):=by
 have h7:=mE hU 0 0;have h8:=mE hU 0 1;simp only [zE,vC,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,Qv,Qx,Qy,Qt] at h7 h8
 have hc:E g 1 0=0:=by linear_combination -h7
 have ya:E g 0 0=E g 1 1:=by linear_combination h8
 have yb:E g 0 0^2=1:=by have hd:=zx h2 g;rw [hc,Qv,Qt,<- ya,<- sq] at hd;exact hd
 have h9:E g 0 0=1:=zK h2 yb;exact zn h9 rfl hc (ya.symm.trans h9)
lemma v7 {P Q:P2} (hPm:P.Monic) (hPi:Irreducible P) (hQm:Q.Monic) (hQi:Irreducible Q) (φ:V (R Q) ≃* V (R P)) (hU1:φ (U (za Q) 1)=U (za P) 1) (hUX:φ (U (za Q) (mk Q X))=U (za P) (mk P X)) (hS:φ (S (za Q))=S (za P)) : P=Q:=by
 have :(sP P).IsMaximal:=q4 hPi;have :(sP Q).IsMaximal:=q4 hQi;let : Field (R P):=field (sP P);let : Field (R Q):=field (sP Q);have h7:(2:R P)=0:=za P;have h8:(2:R Q)=0:=za Q;let σ:R Q->R P:=fun y => E (φ (U h8 y)) 0 1;have x3:∀ y,φ (U h8 y)=U h7 (σ y):=fun y => kq h7 (by rw [<- hU1,<- QA,<- QA,jM,jM,Qs])
 have x4:∀ y,φ (L h8 y)=L h7 (σ y):=fun y => by rw [<- vQ h8 y,QA,QA,hS,x3,vQ]
 have hσ0:σ 0=0:=by have :=x3 0;rw [z9,QB] at this;simpa using (congrArg (fun g => E g 0 1) this).symm
 have hσ1:σ 1=1:=by simpa using congrArg (fun g => E g 0 1) ((x3 1).symm.trans hU1)
 have hσX:σ (mk Q X)=mk P X:=by simpa using congrArg (fun g => E g 0 1) ((x3 (mk Q X)).symm.trans hUX)
 have x0:∀ x y,σ (x+y)=σ x+σ y:=fun x y => by have h:=(x3 (x+y)).symm.trans (by rw [<- jM,QA,x3,x3,jM]);simpa using congrArg (fun g => E g 0 1) h
 have x5:∀ u:(R Q)ˣ,∃ w:(R P)ˣ,w.val=σ u.val/\φ (D u)=D w:=fun u => by
  have yb:φ (D u)*U h7 1*(φ (D u))⁻¹=U h7 (σ (u.val^2)):=by rw [<- hU1,<- QE,<- QA,<- QA,kc,Qx,x3]
  have yi:E (φ (D u)) 1 0=0:=by
   have hc:=mE (show φ (D u)*U h7 1=U h7 (σ (u.val^2))*φ (D u) by simpa [Qp] using congrArg (·*φ (D u)) yb) 0 0
   simp only [zE,vC,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,Qv,Qx,Qy,Qt] at hc
   have yc:σ (u.val^2)≠0:=fun hz => by have h0:U h8 (u.val^2)=1:=φ.injective (by rw [x3,hz,z9,QB]);exact Kq 2 u.ne_zero (by simpa using congrArg (fun g => E g 0 1) h0)
   exact (mul_eq_zero.mp (by linear_combination -hc)).resolve_left yc
  have ya:φ (D u)*L h7 1*(φ (D u))⁻¹=L h7 (σ ((u⁻¹).val^2)):=by rw [<- vQ h7 1,<- hS,<- hU1,<- QA,<- QA,vQ,<- QE,<- QA,<- QA,kd,Qx,x4]
  have ye:E (φ (D u)) 0 1=0:=by
   have hc:=mE (show φ (D u)*L h7 1=L h7 (σ ((u⁻¹).val^2))*φ (D u) by simpa [Qp] using congrArg (·*φ (D u)) ya) 1 1
   simp only [zE,kK,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,Qv,Qx,Qy,Qu] at hc
   have yc:σ ((u⁻¹).val^2)≠0:=fun hz => by have h0:U h8 ((u⁻¹).val^2)=1:=φ.injective (by rw [x3,hz,z9,QB]);exact Kq 2 u⁻¹.ne_zero (by simpa using congrArg (fun g => E g 0 1) h0)
   exact (mul_eq_zero.mp (by linear_combination -hc)).resolve_left yc
  have h9:φ (D u)=U h7 (σ u.val)*L h7 (σ (u⁻¹).val)*U h7 (σ u.val)*S h7:=by rw [kj h8 u,QA,QA,QA,x3,x4,hS]
  have h01':1+σ u.val*σ (u⁻¹).val=0:=by have :=congrArg (fun g => E g 0 1) h9;rw [ye] at this;simp only [zE,vC,kK,kC,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,Qv,Qx,Qy,Qt,Qu] at this;exact this.symm
  have yd:σ u.val*σ (u⁻¹).val=1:=by linear_combination h01'-zc h7 1
  have h00':E (φ (D u)) 0 0=σ u.val:=by have :=congrArg (fun g => E g 0 0) h9;simp only [zE,vC,kK,kC,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,Qv,Qw,Qx,Qy,Qu,yd,zc h7] at this;exact this
  have h11':E (φ (D u)) 1 1=σ (u⁻¹).val:=by have :=congrArg (fun g => E g 1 1) h9;simp only [zE,vC,kK,kC,qU,sum_univ_two,qZ,cons_val_zero,cons_val_one,Qv,Qw,Qx,Qy,Qt,Qu] at this;exact this
  exact ⟨⟨σ u.val,σ (u⁻¹).val,yd,Qq (σ (u⁻¹).val) _ ▸ yd⟩,rfl,zn h00' ye yi h11'⟩
 have x1:∀ x y,σ (x*y)=σ x*σ y:=fun x y => by
  by_cases hx:x=0;· rw [hx,Qw,hσ0,Qw]
  by_cases hy:y=0;· rw [hy,Qv,hσ0,Qv]
  obtain ⟨wx,yn,yj⟩:=x5 (mk0 x hx);obtain ⟨wy,yo,yk⟩:=x5 (mk0 y hy);obtain ⟨wxy,yg,yf⟩:=x5 (mk0 x hx*mk0 y hy)
  have hm:D wxy=D (wx*wy):=by rw [<- yf,<- kB,QA,yj,yk,kB]
  simpa [yg,yn,yo] using congrArg (fun g => E g 0 0) hm
 have x2:∀ p:P2,σ (mk Q p)=mk P p:=fun p => by
  induction p using Polynomial.induction_on' with
  | add a b iha ihb => rw [Qz,Qz,x0,iha,ihb]
  | monomial n c =>
   rw [<- C_mul_X_pow_eq_monomial,QA,QA,QD,QD,x1,show σ (mk Q (C c))=mk P (C c) by rcases zy c with rfl | rfl <;> simp [hσ0,hσ1]]
   congr 1;induction n with | zero => simp [hσ1] | succ k ihk => rw [Kf,Kf,x1,ihk,hσX]
 exact jy hPm hQm hQi (by rw [<- zh,<- x2 Q,zh.mpr (KK Q),hσ0]) hPi.not_isUnit
noncomputable def zt (s:Finset P2) : V (R (∏ P∈s,P)) →* (∀ P:s,V (R P.1)) :=MonoidHom.pi fun P => sM
 (zb (q9 id P.2))
lemma va {F:Type*} [Field F] [Fintype F] (h2:(2:F)=0) (hq:4<=Fintype.card F):60<=Fintype.card (V F):=by
 let f:F×{u:F // u≠0}×F->V F:=fun ⟨a,u,b⟩ =>
  U h2 a*S h2*D (mk0 u.1 u.2)*U h2 b
 let e:(F×{u:F // u≠0}×F) ⊕ ({u:F // u≠0}×F)->V F:=fun s =>
  match s with
  | Sum.inl ⟨a,u,b⟩ => U h2 a*S h2*D (mk0 u.1 u.2)*U h2 b
  | Sum.inr ⟨u,b⟩ => U h2 b*D (mk0 u.1 u.2)
 have h9:fJ e:=fun x y hxy => by
  cases x with
  | inl p1 => cases y with
   | inl p2 =>
    rcases p1 with ⟨a1,u1,b1⟩;rcases p2 with ⟨a2,u2,b2⟩
    have h7:=congrArg (fun g => E g 1 0) hxy;have h8:=congrArg (fun g => E g 0 0) hxy;have yb:=congrArg (fun g => E g 1 1) hxy;simp [e,qU] at h7 h8 yb;have hu:u1=u2:=Y h7;subst hu;have ha:a1=a2:=mul_right_cancel₀ u1.2 h8;have hb:b1=b2:=mul_left_cancel₀ u1.2 yb;subst ha;subst hb;rfl
   | inr p2 =>
    rcases p1 with ⟨a1,u1,b1⟩;rcases p2 with ⟨u2,b2⟩
    have h7:=congrArg (fun g => E g 1 0) hxy;simp [e,qU] at h7;exact absurd h7 u1.2
  | inr p1 => cases y with
   | inl p2 =>
    rcases p1 with ⟨u1,b1⟩;rcases p2 with ⟨a2,u2,b2⟩
    have h7:=congrArg (fun g => E g 1 0) hxy;simp [e,qU] at h7;exact absurd h7.symm u2.2
   | inr p2 =>
    rcases p1 with ⟨u1,b1⟩;rcases p2 with ⟨u2,b2⟩
    have h8:=congrArg (fun g => E g 0 0) hxy;have ya:=congrArg (fun g => E g 0 1) hxy;simp [e,qU] at h8 ya;have hu:u1=u2:=Y h8;subst hu;have hb:b1=b2:=mul_right_cancel₀ (inv_ne_zero u1.2) ya;subst hb;rfl
 have yc:=qw e h9
 have yd:Fintype.card {u:F // u≠0}=Fintype.card F-1:=by have :=jX (0:F);omega
 simp only [Fintype.card_sum,Fintype.card_prod,yd] at yc;set q:=Fintype.card F
 have : q*((q-1)*q)+(q-1)*q>=60:=by
  have h1:4<=q:=hq;have h2':3<=q-1:=by omega
  have h3:12<=(q-1)*q:=Nat.mul_le_mul h2' h1;have h4:48<=q*((q-1)*q):=Nat.mul_le_mul h1 h3
  have h5:60<=q*((q-1)*q)+(q-1)*q:=by omega
  exact h5
 convert this.trans yc
lemma vI {P:P2} (hPm:P.Monic) (hd1:P.natDegree=1) : letI:Fintype (R P):=@oF (R P) (ji hPm)
 Fintype.card (V (R P))<=6:=by
 let : Fintype (R P):=@oF (R P) (ji hPm);have :(sP P).IsMaximal:=q4 (irreducible_of_degree_eq_one (by rw [qD hPm.ne_zero,hd1];rfl));let : Field (R P):=field (sP P);have h7:(2:R P)=0:=za P
 have h8:∀ x:R P,x=0\/x=1:=fun x => by
  obtain ⟨p,rfl⟩:=q5 x
  have hr:p %ₘ P=C ((p %ₘ P).coeff 0):=by
   ext n;cases n with
   | zero => simp
   | succ n =>
    rw [coeff_C_succ];by_cases h0:p %ₘ P=0
    · simp [h0]
    · have ya:=qQ p hPm;rw [qD h0,qD hPm.ne_zero,hd1] at ya;exact qp (lt_of_lt_of_le (qj.mp ya) (by omega))
  rw [<- z8,hr];rcases zy ((p %ₘ P).coeff 0) with h0 | h1
  · left;simp [h0]
  · right;simp [h1]
 let S6:Finset (V (R P)):={1,U h7 1,S h7,U h7 1*S h7,S h7*U h7 1,S h7*U h7 1*S h7}
 have yb:∀ g:V (R P),g∈S6:=fun g => by
  have hd:=zx h7 g
  rcases h8 (E g 0 0) with ha | ha <;> rcases h8 (E g 0 1) with hb | hb <;> rcases h8 (E g 1 0) with hc | hc <;> rcases h8 (E g 1 1) with hd' | hd'
  all_goals simp only [ha,hb,hc,hd',Qv,Qx,Qt,Qu] at hd
  all_goals (try exact absurd hd KM)
  all_goals (try exact absurd hd (by rw [zc h7];exact KM))
  all_goals simp only [S6,K2,Finset.mem_singleton]
  · right;right;left;exact zn (by simp [ha]) (by simp [hb]) (by simp [hc]) (by simp [hd'])
  · right;right;right;right;left;exact zn (by simp [ha,qU]) (by simp [hb,qU]) (by simp [hc,qU]) (by simp [hd',qU])
  · left;exact zn (by simp [ha]) (by simp [hb]) (by simp [hc]) (by simp [hd'])
  · right;right;right;right;right;exact zn (by simp [ha,qU]) (by simp [hb,qU]) (by simp [hc,qU]) (by simp [hd',qU])
  · right;left;exact zn (by simp [ha]) (by simp [hb]) (by simp [hc]) (by simp [hd'])
  · right;right;right;left;exact zn (by simp [ha,qU]) (by simp [hb,qU]) (by simp [hc,qU]) (by simp [hd',qU])
 have : Fintype (V (R P)):=@oF _ (vh hPm)
 exact (Finset.card_le_card fun g _ => yb g).trans (by
  dsimp [S6];exact (fC _ _).trans (Nat.succ_le_succ ((fC _ _).trans (Nat.succ_le_succ ((fC _ _).trans (Nat.succ_le_succ ((fC _ _).trans (Nat.succ_le_succ ((fC _ _).trans (Nat.succ_le_succ (by simp)))))))))))
lemma jB {P:P2} (hPm:P.Monic) (hd1:P.natDegree=1) : P=X\/P=X+1:=by
 have hP:P=C (P.coeff 0)+C (P.coeff 1)*X:=by
  ext n;match n with
  | 0 => simp
  | 1 => simp
  | n+2 => simp [qp (show P.natDegree < n+2 by omega)]
 have h7:P.coeff 1=1:=by rw [<- hd1];exact hPm.leadingCoeff
 rw [h7,QB,Qy] at hP
 rcases zy (P.coeff 0) with h0 | h1
 · left;simpa [h0] using hP
 · right;rw [hP,h1,QB,Qs]
lemma zD {P:P2} (_hPm:P.Monic) (hPi:Irreducible P) (hd2:2<=P.natDegree) [Fintype (R P)]:4<=Fintype.card (R P):=by
 have : (sP P).IsMaximal :=q4 hPi;let : Field (R P):=field (sP P);have yc:(2:R P)=0:=za P
 have ya:mk P X≠0:=fun h0 => by have :=QL (zh.mp h0) X_ne_zero;rw [QO] at this;omega
 have yb:mk P X≠1:=fun h1 => by
  have yd:(X-1:P2)≠0:=fun hz => by have :=congrArg (fun p:P2 => p.coeff 1) hz;simp [coeff_one] at this
  have :=QL (zA.mp h1) yd
  have : (X-1:P2).natDegree<=1:=by compute_degree!
  omega
 have hc:({0,1,mk P X,mk P X+1} : Finset (R P)).card=4:=by
  have h7:mk P X+1≠0:=fun h => yb (by have :=zc yc 1;linear_combination h-this);have h8:mk P X+1≠1:=fun h => ya (by linear_combination h);have h9:mk P X+1≠mk P X:=fun h => KL (α:=R P) (by linear_combination h)
  rw [K0,K0,K0,K1] <;>
   simp [ya.symm,yb.symm,h7.symm,h8.symm,h9.symm]
 exact hc ▸ K6 _
lemma kH {A:Type*} [CommRing A] (h2:(2:A)=0) (q:A) (n:ℕ) (M:kI A) : ∃ M':kI A,(1+q•M)^(2^n)=1+q^(2^n)•M':=by
 induction n with
 | zero => exact ⟨M,by simp⟩
 | succ k ih =>
  obtain ⟨M',h7⟩:=ih;refine ⟨M'*M',?_⟩
  rw [Kf,Ki,h7,sq,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Qf,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,smul_smul,Qf,<- Qr,Qr (1:kI A),
   show q^(2^k)•M'+q^(2^k)•M'=0 by ext i j;simp [smul_eq_mul,zc h2],
   Qt,<- sq,<- Ki]
lemma ki (n:ℕ):4^n % 3=1:=by
 induction n with
 | zero => rfl
 | succ k ih => rw [Kf,Nat.mul_mod,ih]
lemma kJ {A:Type*} [CommRing A] (h2:(2:A)=0) : (U h2 1*S h2)^3=1:=by
 have h7:E (U h2 1*S h2)=!![1,1;1,0]:=by ext i j;fin_cases i <;> fin_cases j <;> simp [qU]
 refine zn ?_ ?_ ?_ ?_ <;>
  simp [Kf,h7,qU,zc h2]
lemma vT {Q:P2} (hQm:Q.Monic) (hQi:Irreducible Q) (hQd1:Q.natDegree=1) (NQ:Subgroup (V (R Q))) (hNQ_norm:NQ.Normal) (hS_in_NQ:S (za Q)∈NQ):NQ=⊤:=by
 have : (sP Q).IsMaximal :=q4 hQi;let : Field (R Q):=field (sP Q);have h7:(2:R Q)=0:=za Q
 have yc:L h7 1∈NQ:=by
  have h9:=hNQ_norm.conj_mem (S h7) hS_in_NQ (U h7 1);have yb:(1:R Q)+1=0:=zc h7 1
  have ye:U h7 1*S h7*(U h7 1)⁻¹=L h7 1:=by
   rw [vk]
   refine zn ?_ ?_ ?_ ?_ <;>
    simp [qU,yb]
  rwa [ye] at h9
 have yd:U h7 1∈NQ:=by have :=hNQ_norm.conj_mem (L h7 1) yc (S h7);rwa [v0,kN] at this
 have h8:∀ x:R Q,U h7 x∈NQ:=fun x => by
  obtain ⟨p,rfl⟩:=q5 x;rw [<- z8]
  have hr:p %ₘ Q=C ((p %ₘ Q).coeff 0):=by
   apply Polynomial.ext;intro n;cases n with
   | zero => simp
   | succ n =>
    rw [coeff_C_succ]
    by_cases h0:p %ₘ Q=0;· simp [h0]
    · have ya:=qQ p hQm;rw [qD h0,qD hQm.ne_zero,hQd1] at ya;exact qp (lt_of_lt_of_le (qj.mp ya) (by omega))
  rw [hr];rcases zy ((p %ₘ Q).coeff 0) with h0 | h1
  · simp [h0,z9,NQ.one_mem]
  · simpa [h1] using yd
 exact ju h7 NQ h8 hS_in_NQ
lemma vo {Q:P2} {t:Finset P2} (hQn:Q ∉ t) (hQm:Q.Monic) (hQi:Irreducible Q) (hQd1:Q.natDegree=1) (ht:∀ P∈t,P.Monic/\Irreducible P) (G:Subgroup (∀ P:(insert Q t:Finset P2),V (R P.1))) (hG_eq:G=(H (∏ P∈insert Q t,P)).map (zt (insert Q t))) (pr1:(∀ P:(insert Q t:Finset P2),V (R P.1)) →* V (R Q)) (hpr1:∀ g,pr1 g=g ⟨Q,q8 Q t⟩) (pr2:(∀ P:(insert Q t:Finset P2),V (R P.1)) →* (∀ P:t,V (R P.1))) (hpr2:∀ g P,pr2 g P=g ⟨P.1,q7 P.2⟩) (NQ:Subgroup (V (R Q))) (hNQ_norm:NQ.Normal) (ψ:(∀ P:t,V (R P.1)) →* V (R Q) ⧸ NQ) (hψ_eq:∀ g∈G,ψ (pr2 g)=(pr1 g:V (R Q) ⧸ NQ)) (ι:(P:t)->V (R P.1) →* (∀ P':t,V (R P'.1))) (hι:∀ P x P',ι P x P'=if h:P'=P then h ▸ x else 1) (hge2_triv:∀ P:t,2<=P.1.natDegree->∀ x:V (R P.1),ψ (ι P x)=1) : NQ=⊤:=by
 have h8:(2:R Q)=0:=za Q;have yb:=jB hQm hQd1;set h7:=∏ P∈insert Q t,P
 have yc:S h8∈NQ:=by
  let g0:V (R h7):=U (za h7) (mk h7 Q)*S (za h7);let g:=zt (insert Q t) (g0^3);have hg:g∈G:=hG_eq ▸ ⟨g0^3,(H h7).pow_mem ((H h7).mul_mem (zO h7 Q (by omega)) (je h7)) 3,rfl⟩
  have yf:pr1 g=S h8:=by rw [show pr1 g=(pr1 (zt (insert Q t) g0))^3 by simp [g,QD],show pr1 (zt (insert Q t) g0)=S h8 by rw [hpr1];change sM (zb _) (U (za h7) (mk h7 Q)*S (za h7))=S h8;rw [QA,jp,jz,zf,zh.mpr (KK Q),z9,Qy],show S h8^3=S h8*S h8*S h8 by rw [Kf,pow_two],v8,Qy]
  have ye:ψ (pr2 g)=1:=by
   have yk:∀ u:Finset t,ψ (fun P:t => if P∈u then pr2 g P else 1)=1:=fun u => by
    induction u using Finset.induction_on with
    | empty => rw [show (fun P:t => if P∈(∅:Finset t) then pr2 g P else 1)=1 from funext fun _ => by simp,QB]
    | @insert P u hPu ihu =>
     rw [show (fun P':t => if P'∈insert P u then pr2 g P' else 1)=ι P (pr2 g P)*(fun P':t => if P'∈u then pr2 g P' else 1) from funext fun P' => by
      change _=ι P (pr2 g P) P'*_
      by_cases h:P'=P
      · subst h;simp [hι,hPu]
      · simp [hι,h],QA,ihu,Qx]
     by_cases hPd2:2<=P.1.natDegree
     · exact hge2_triv P hPd2 _
     · have ⟨hPm,hPi⟩:=ht P.1 P.2
       have yi:P.1.natDegree=1:=by
        have h1:1<=P.1.natDegree:=by by_contra h0;push Not at h0;exact hPi.not_isUnit (eq_one_of_monic_natDegree_zero hPm (by omega) ▸ isUnit_one)
        omega
       have yh:mk P.1 Q=1:=by
        rcases yb with rfl | rfl <;> rcases jB hPm yi with hPeq | hPeq
        · exact absurd hPeq.symm (fun he => hQn (he ▸ P.2))
        · rw [hPeq];have h0:mk (X+1) (X+1)=0:=zh.mpr (KK _);rw [Qz,QB] at h0;linear_combination h0-zc (za (X+1)) 1
        · rw [hPeq,Qz,QB,zh.mpr (KK X),Qu]
        · exact absurd hPeq.symm (fun he => hQn (he ▸ P.2))
       rw [show pr2 g P=(pr2 (zt (insert Q t) g0) P)^3 by simp [g,QD],show pr2 (zt (insert Q t) g0) P=U (za P.1) 1*S (za P.1) by rw [hpr2];change sM (zb _) (U (za h7) (mk h7 Q)*S (za h7))=_;rw [QA,jp,jz,zf,yh],kJ (za P.1),QB,QB]
   exact (show (fun P:t => if P∈(univ:Finset t) then pr2 g P else 1)=pr2 g from funext fun P => if_pos (qd P)) ▸ yk univ
  have hq:=hψ_eq g hg;rw [yf,ye] at hq;exact (QuotientGroup.eq_one_iff (N:=NQ) (x:=S h8)).mp hq.symm
 exact vT hQm hQi hQd1 NQ hNQ_norm yc
lemma j7 (s:Finset P2) (hs:∀ P∈s,P.Monic/\Irreducible P) : (H (∏ P∈s,P)).map (zt s)=⊤:=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [eq_top_iff];intro g _;exact ⟨1,(H _).one_mem,funext fun P => absurd P.2 (Finset.notMem_empty _)⟩
 | @insert Q t hQn ih =>
  have ⟨yd,yi⟩:=hs Q (q8 Q t);have ht:∀ P∈t,P.Monic/\Irreducible P:=fun P hP => hs P (q7 hP);set h7:=∏ P∈insert Q t,P;set ok:=∏ P∈t,P;have oi:h7=Q*ok:=Finset.prod_insert hQn;have : Fintype (R Q):=@oF (R Q) (ji yd);set G:=(H h7).map (zt (insert Q t));let h8:(∀ P:(insert Q t:Finset P2),V (R P.1)) →* V (R Q):=Pi.evalMonoidHom (fun P:(insert Q t:Finset P2) => V (R P.1)) ⟨Q,q8 Q t⟩;let h9:(∀ P:(insert Q t:Finset P2),V (R P.1)) →* (∀ P:t,V (R P.1)):=MonoidHom.pi fun P => Pi.evalMonoidHom (fun R':(insert Q t:Finset P2) => V (R R'.1)) ⟨P.1,q7 P.2⟩
  have yc:G.map h8=⊤:=by show ((H h7).map (zt (insert Q t))).map h8=⊤;rw [Subgroup.map_map,show h8.comp (zt (insert Q t))=sM (zb (show Q∣h7 from q9 id (q8 Q t))) from rfl,zI,jq yd yi]
  have ye:ok∣h7:=oi ▸ KI ok Q
  have ya:G.map h9=⊤:=by
   have yq:h9.comp (zt (insert Q t))=(zt t).comp (sM (zb ye)):=by apply MonoidHom.ext;intro g;funext P;ext i j;exact (zG (q9 id P.2) ye (E g i j)).symm
   rw [Subgroup.map_map,yq,<- Subgroup.map_map,zI,ih ht]
  let NQ:Subgroup (V (R Q)):={carrier:={a | ∃ g∈G,h8 g=a/\h9 g=1},one_mem':=⟨1,G.one_mem,rfl,rfl⟩,mul_mem':=fun ⟨g1,yv,ob,oc⟩ ⟨g2,yo,od,oe⟩ => ⟨g1*g2,G.mul_mem yv yo,by rw [QA,ob,od],by rw [QA,oc,oe,Qx]⟩,inv_mem':=fun ⟨g,hg,ha,hb⟩ => ⟨g⁻¹,G.inv_mem hg,by rw [QE,ha],by rw [QE,hb,inv_one]⟩}
  have yb:NQ.Normal:=⟨fun a ⟨g,hg,ha,hb⟩ x => by obtain ⟨h,hh,o0⟩:x∈G.map h8:=yc ▸ trivial;exact ⟨h*g*h⁻¹,G.mul_mem (G.mul_mem hh hg) (G.inv_mem hh),by simp [QA,QE,ha,o0],by simp [QA,QE,hb]⟩⟩
  have y3:NQ=⊤->G=⊤:=fun htop => by
   rw [eq_top_iff];intro y _;obtain ⟨g,hg,yo⟩:h9 y∈G.map h9:=ya ▸ trivial;obtain ⟨k,hk,o3,o4⟩:h8 y*(h8 g)⁻¹∈NQ:=htop ▸ trivial
   rw [show y=k*g from funext fun P => by
    by_cases hPQ:P.1=Q
    · rw [show P=⟨Q,q8 Q t⟩ from Y hPQ];change h8 y=h8 k*h8 g;rw [o3,inv_mul_cancel_right]
    · have ol:P.1∈t:=(K2.mp P.2).resolve_left hPQ;change y P=k P*g P;rw [show k P=1 from congrFun o4 ⟨P.1,ol⟩,show g P=y P from congrFun yo ⟨P.1,ol⟩,Qy]]
   exact G.mul_mem hk hg
  have : (sP Q).IsMaximal:=q4 yi;let : Field (R Q):=field (sP Q);let : Fintype (R Q):=@oF (R Q) (ji yd);have yf:(2:R Q)=0:=za Q;let : NQ.Normal:=yb;let eT:=∀ P:t,V (R P.1)
  have x5:∀ b:eT,∃ a:V (R Q) ⧸ NQ,∀ g∈G,h9 g=b->(h8 g:V (R Q) ⧸ NQ)=a:=fun b => by obtain ⟨g0,oy,ow⟩:b∈G.map h9:=ya ▸ trivial;exact ⟨h8 g0,fun g hg hb => qI.mpr ⟨g⁻¹*g0,G.mul_mem (G.inv_mem hg) oy,by simp [QA,QE],by simp [QA,QE,hb,ow]⟩⟩
  let ψ:eT →* V (R Q) ⧸ NQ:={toFun:=fun b => (x5 b).choose,map_one':=((x5 1).choose_spec 1 G.one_mem rfl).symm,map_mul':=fun b1 b2 => by obtain ⟨g1,yv,h1⟩:b1∈G.map h9:=ya ▸ trivial;obtain ⟨g2,yo,h2⟩:b2∈G.map h9:=ya ▸ trivial;rw [<- (x5 (b1*b2)).choose_spec (g1*g2) (G.mul_mem yv yo) (by simp [QA,h1,h2]),<- (x5 b1).choose_spec g1 yv h1,<- (x5 b2).choose_spec g2 yo h2,QA];rfl}
  have x6:∀ g∈G,ψ (h9 g)=(h8 g:V (R Q) ⧸ NQ):=fun g hg => ((x5 (h9 g)).choose_spec g hg rfl).symm
  let ι (P:t):V (R P.1) →* eT:=
   { toFun:=fun x P' => if h:P'=P then h ▸ x else 1
     map_one':=funext fun P' => by
      change (if h:P'=P then h ▸ (1:V (R P.1)) else 1)=1
      by_cases h:P'=P
      · subst h;rw [dif_pos rfl]
      · rw [dif_neg h]
     map_mul':=fun x y => funext fun P' => by
      change (if h:P'=P then h ▸ (x*y) else 1)=(if h:P'=P then h ▸ x else 1)*(if h:P'=P then h ▸ y else 1)
      by_cases h:P'=P
      · subst h;rw [dif_pos rfl,dif_pos rfl,dif_pos rfl]
      · rw [dif_neg h,dif_neg h,dif_neg h,Qx]}
  have x4:∀ b:eT,∃ l:List eT,l.prod=b/\∀ f∈l,∃ P:t,∃ x:V (R P.1),ι P x=f:=fun b => by
   have oq:∀ u:Finset t,∃ l:List eT,(∀ P:t,l.prod P=if P∈u then b P else 1)/\∀ f∈l,∃ P:t,∃ x:V (R P.1),ι P x=f:=fun u => by
    induction u using Finset.induction_on with
    | empty => exact ⟨[],fun _ => (if_neg (Finset.notMem_empty _)).symm,by simp⟩
    | @insert P u hPu ihu =>
     obtain ⟨l,yk,yj⟩:=ihu;refine ⟨ι P (b P)::l,fun P' => ?_,fun f hf => (List.mem_cons.mp hf).elim (fun h => ⟨P,b P,h.symm⟩) (yj f)⟩;simp only [List.prod_cons,ι,MonoidHom.coe_mk,OneHom.coe_mk];change (if h:P'=P then h ▸ b P else 1)*l.prod P'=if P'∈insert P u then b P' else 1;rw [yk]
     by_cases h:P'=P
     · subst h;simp [hPu]
     · simp [h]
   obtain ⟨l,yk,yj⟩:=oq univ;exact ⟨l,funext fun P => by simpa using yk P,yj⟩
  have yh:∀ P:P2,P.Monic->Irreducible P->1<=P.natDegree:=fun P hPm hPi => by by_contra h0;push Not at h0;exact hPi.not_isUnit (eq_one_of_monic_natDegree_zero hPm (by omega) ▸ isUnit_one)
  refine y3 ?_
  by_cases hQd2:2<=Q.natDegree
  · by_contra hne
    have yw:NQ=⊥:=by by_contra yn;exact hne (zU yf (zD yd yi hQd2) NQ yb yn)
    have x0:∀ b:eT,∃! a:V (R Q),∃ g∈G,h8 g=a/\h9 g=b:=fun b => by obtain ⟨g,hg,on⟩:b∈G.map h9:=ya ▸ trivial;exact ⟨h8 g,⟨g,hg,rfl,on⟩,fun a ⟨g',hg',ha',hb'⟩ => mul_inv_eq_one.mp (Subgroup.mem_bot.mp (yw ▸ ⟨g'*g⁻¹,G.mul_mem hg' (G.inv_mem hg),by simp [QA,QE,ha'],by simp [QA,QE,hb',on]⟩))⟩
    let ψ0:eT →* V (R Q):={toFun:=fun b => (x0 b).choose,map_one':=((x0 1).choose_spec.2 1 ⟨1,G.one_mem,rfl,rfl⟩).symm,map_mul':=fun b1 b2 => by obtain ⟨g1,yv,ob,oc⟩:=(x0 b1).choose_spec.1;obtain ⟨g2,yo,od,oe⟩:=(x0 b2).choose_spec.1;exact ((x0 (b1*b2)).choose_spec.2 _ ⟨g1*g2,G.mul_mem yv yo,by simp [QA,ob,od],by simp [QA,oc,oe]⟩).symm}
    have x1:∀ g∈G,ψ0 (h9 g)=h8 g:=fun g hg => ((x0 (h9 g)).choose_spec.2 (h8 g) ⟨g,hg,rfl,rfl⟩).symm
    have x2:Surjective ψ0:=fun a => by obtain ⟨g,hg,ha⟩:a∈G.map h8:=yc ▸ trivial;exact ⟨h9 g,by rw [x1 g hg,ha]⟩
    obtain ⟨P0,ys⟩:∃ P0:t,(ψ0.comp (ι P0)).range≠⊥:=by
     by_contra hall;push Not at hall
     have oj:∀ b:eT,ψ0 b=1:=fun b => by
      obtain ⟨l,rfl,hl⟩:=x4 b
      induction l with
      | nil => simp
      | cons f fs ihfs =>
       rw [List.prod_cons,QA,ihfs (fun x hx => hl x (List.mem_cons_of_mem _ hx)),Qx];obtain ⟨P,x,rfl⟩:=hl f List.mem_cons_self;have yt:ψ0 (ι P x)∈(ψ0.comp (ι P)).range:=⟨x,rfl⟩;rwa [hall P,Subgroup.mem_bot] at yt
     obtain ⟨b,hb⟩:=x2 (S yf);rw [oj b] at hb;have :=congrArg (fun g => E g 1 0) hb;simp at this
    have yu:(ψ0.comp (ι P0)).range.Normal:=⟨fun a ⟨x,hx⟩ y => by
     obtain ⟨b,rfl⟩:=x2 y;refine ⟨b P0*x*(b P0)⁻¹,?_⟩;rw [<- hx];change ψ0 (ι P0 (b P0*x*(b P0)⁻¹))=ψ0 b*ψ0 (ι P0 x)*(ψ0 b)⁻¹;rw [<- QE,<- QA,<- QA];congr 1;funext P';change ι P0 (b P0*x*(b P0)⁻¹) P'=b P'*ι P0 x P'*(b P')⁻¹
     by_cases h:P'=P0
     · subst h;simp [ι]
     · simp [ι,h]⟩
    have ⟨hP0m,hP0i⟩:=ht P0.1 P0.2;have : Fintype (R P0.1):=@oF (R P0.1) (ji hP0m);have ym:(ψ0.comp (ι P0)).range=⊤:=zU yf (zD yd yi hQd2) _ yu ys
    have og:2<=P0.1.natDegree:=by
     by_contra hlt;push Not at hlt;have : Fintype (V (R P0.1)):=@oF _ (vh hP0m)
     have oh:=Fintype.card_le_of_surjective (ψ0.comp (ι P0)) fun a => by obtain ⟨x,hx⟩:a∈(ψ0.comp (ι P0)).range:=ym ▸ trivial;exact ⟨x,hx⟩
     have ov:=va yf (zD yd yi hQd2);have h6:=vI hP0m (by have :=yh P0.1 hP0m hP0i;omega)
     have hle':Fintype.card (V (R Q))<=Fintype.card (V (R P0.1)):=by convert oh
     have h6':Fintype.card (V (R P0.1))<=6:=by convert h6
     exact absurd (ov.trans (hle'.trans h6')) (by decide)
    have : (sP P0.1).IsMaximal:=q4 hP0i;let : Field (R P0.1):=field (sP P0.1)
    have yx:fJ (ψ0.comp (ι P0)):=(MonoidHom.ker_eq_bot_iff _).mp (by
     by_contra hne'
     have ht':(ψ0.comp (ι P0)).ker=⊤:=zU (za P0.1) (zD hP0m hP0i og) _ (ψ0.comp (ι P0)).normal_ker hne';exact ys (eq_bot_iff.mpr fun _ ⟨x,hx⟩ => hx ▸ (ht' ▸ trivial:x∈(ψ0.comp (ι P0)).ker)))
    have yg:Surjective (ψ0.comp (ι P0)):=fun a => by obtain ⟨x,hx⟩:a∈(ψ0.comp (ι P0)).range:=ym ▸ trivial;exact ⟨x,hx⟩
    have yl:∀ P':t,P'≠P0->∀ x:V (R P'.1),ψ0 (ι P' x)=1:=fun P' hne' x => by
     have y0:∀ a:V (R Q),ψ0 (ι P' x)*a=a*ψ0 (ι P' x):=fun a => by
      obtain ⟨y,rfl⟩:=yg a;change ψ0 (ι P' x)*ψ0 (ι P0 y)=ψ0 (ι P0 y)*ψ0 (ι P' x);rw [<- QA,<- QA];congr 1;funext R';change ι P' x R'*ι P0 y R'=ι P0 y R'*ι P' x R'
      by_cases h1:R'=P'
      · subst h1;simp [ι,hne']
      · by_cases h2:R'=P0
        · subst h2;simp [ι,hne'.symm]
        · simp [ι,h1,h2]
     exact vN yf (y0 _) (y0 _)
    have x3:∀ b:eT,ψ0 b=ψ0 (ι P0 (b P0)):=fun b => by
     obtain ⟨l,rfl,hl⟩:=x4 b
     induction l with
     | nil => change ψ0 1=ψ0 (ι P0 1);simp
     | cons f fs ihfs =>
      rw [List.prod_cons,QA,ihfs fun x hx => hl x (List.mem_cons_of_mem _ hx)];obtain ⟨P',x,rfl⟩:=hl f List.mem_cons_self;rw [show (ι P' x*fs.prod) P0=ι P' x P0*fs.prod P0 from rfl,show ι P0 (ι P' x P0*fs.prod P0)=ι P0 (ι P' x P0)*ι P0 (fs.prod P0) from QA _ _ _,QA];congr 1
      by_cases h:P'=P0
      · subst h;simp [ι]
      · rw [show ι P' x P0=1 from dif_neg (fun he => h he.symm),QB,QB,yl P' h x]
    let φ:V (R P0.1) ≃* V (R Q):=MulEquiv.ofBijective (ψ0.comp (ι P0)) ⟨yx,yg⟩
    have y9:∀ q:P2,q.natDegree<=2->φ (U (za P0.1) (mk P0.1 q))=U yf (mk Q q):=fun q hq => by
     have h:=x1 _ ⟨_,zO h7 q hq,rfl⟩;rw [x3] at h
     have y6:(h9 (zt (insert Q t) (U (za h7) (mk h7 q)))) P0=U (za P0.1) (mk P0.1 q):=by change sM (zb _) (U (za h7) (mk h7 q))=_;rw [jp,zf]
     have y5:h8 (zt (insert Q t) (U (za h7) (mk h7 q)))=U yf (mk Q q):=by change sM (zb _) (U (za h7) (mk h7 q))=_;rw [jp,zf]
     change ψ0 (ι P0 _)=_;rwa [y6,y5] at h
    have x7:φ (S (za P0.1))=S yf:=by
     have h:=x1 _ ⟨_,je h7,rfl⟩;rw [x3] at h
     rw [show (h9 (zt (insert Q t) (S (za h7)))) P0=S (za P0.1) by simp [h9,zt,jz],show h8 (zt (insert Q t) (S (za h7)))=S yf by simp [h8,zt,jz]] at h;exact h
    exact hQn (v7 yd yi hP0m hP0i φ (by simpa using y9 1 (by simp)) (y9 X (by simp)) x7 ▸ P0.2)
  · push Not at hQd2;have yz:Q.natDegree=1:=by have :=yh Q yd yi;omega
    have yr:∀ P:t,2<=P.1.natDegree->∀ x:V (R P.1),ψ (ι P x)=1:=fun P hPd2 x => by
     have ⟨hPm,hPi⟩:=ht P.1 P.2;have : (sP P.1).IsMaximal:=q4 hPi;let : Field (R P.1):=field (sP P.1);have : Fintype (R P.1):=@oF (R P.1) (ji hPm)
     have y4:(ψ.comp (ι P)).ker=⊤:=by
      by_contra hne
      have yn:(ψ.comp (ι P)).ker=⊥:=by by_contra hne';exact hne (zU (za P.1) (zD hPm hPi hPd2) _ (ψ.comp (ι P)).normal_ker hne')
      have : Fintype (V (R P.1)):=@oF _ (vh hPm);have oh:=qw (ψ.comp (ι P)) ((MonoidHom.ker_eq_bot_iff _).mp yn);have om:=va (za P.1) (zD hPm hPi hPd2)
      have o5:Fintype.card (V (R Q) ⧸ NQ)<=6:=by
       have oa:=q6 NQ;simp only [q0] at oa
       calc Fintype.card (V (R Q) ⧸ NQ)<=Fintype.card (V (R Q) ⧸ NQ)*Fintype.card NQ:=Nat.le_mul_of_pos_right _ qz
        _ = Fintype.card (V (R Q)):=oa.symm
        _ <= 6:=by convert vI yd yz
      exact absurd ((show 60<=Fintype.card (V (R P.1)) by convert om).trans ((show Fintype.card (V (R P.1))<=Fintype.card (V (R Q) ⧸ NQ) by convert oh).trans o5)) (by decide)
     exact (y4 ▸ trivial:x∈(ψ.comp (ι P)).ker)
    exact vo hQn yd yi yz ht G rfl h8 (fun _ => rfl) h9 (fun _ _ => rfl) NQ yb ψ x6 ι (fun _ _ _ => rfl) yr
lemma kr {P:P2} {t:ℕ} (ht:1<=t) (c:R (P^(t+1)))
 {h:V (R (P^(t+1)))}
 (hh:sM (zb (qC P (by omega:t+1≠0))) h =U (za P) 1*S (za P)) :
 h*L (za (P^(t+1))) (mk (P^(t+1)) P^t*c)*h⁻¹ *(L (za (P^(t+1))) (mk (P^(t+1)) P^t*c))⁻¹ =
 zg P (t+1) (by omega) 0 c c:=by
 have h2:=za (P^(t+1))
 rw [show mk (P^(t+1)) P^t*c=mk (P^(t+1)) P^((t+1)-1)*c by rfl,vL (by omega) c,
  zH (by omega) (by rw [hh,QA,jp,jz];simp :
   sM _ h=sM _ (U h2 1*S h2)),jZ,show U h2 1*S h2*zg P (t+1) (by omega) 0 0 c*(U h2 1*S h2)⁻¹ =
   U h2 1*(S h2*zg P (t+1) (by omega) 0 0 c*S h2)*U h2 1 by
   rw [_root_.mul_inv_rev,v0,vk];simp [Qp],j6,jK,zW]
 refine z6 (by omega) ?_ ?_ ?_ <;> simp
lemma ks {P:P2} {t:ℕ} (ht:1<=t) (b:R (P^(t+1)))
 {h:V (R (P^(t+1)))}
 (hh:sM (zb (qC P (by omega:t+1≠0))) h =U (za P) 1*S (za P)) :
 h*U (za (P^(t+1))) (mk (P^(t+1)) P^t*b)*h⁻¹ *(U (za (P^(t+1))) (mk (P^(t+1)) P^t*b))⁻¹ =
 zg P (t+1) (by omega) b 0 b:=by
 have h2:=za (P^(t+1))
 rw [show mk (P^(t+1)) P^t*b=mk (P^(t+1)) P^((t+1)-1)*b by rfl,j0 (by omega) b,
  zH (by omega) (by rw [hh,QA,jp,jz];simp :
   sM _ h=sM _ (U h2 1*S h2)),jZ,show U h2 1*S h2*zg P (t+1) (by omega) 0 b 0*(U h2 1*S h2)⁻¹ =
   U h2 1*(S h2*zg P (t+1) (by omega) 0 b 0*S h2)*U h2 1 by
   rw [_root_.mul_inv_rev,v0,vk];simp [Qp],j6,jK,zW]
 refine z6 (by omega) ?_ ?_ ?_ <;> simp [zc (za P)]
lemma vF {F:Type*} [Field F] (h2:(2:F)=0) (v:Fin 2->F) (hv:∃ x y:F,x*v 0+y*v 1=1) : ∃ g:V F,E g *ᵥ ![1,0]=v:=by
 by_cases h1:v 1=0
 · obtain ⟨x,_,h7⟩:=hv;rw [h1,Qv,Qt] at h7
   have h0:v 0≠0:=fun hz => by simp [hz] at h7
   refine ⟨D (mk0 (v 0) h0),?_⟩
   ext i;fin_cases i <;> simp [Matrix.mulVec,dotProduct,h1]
 · refine ⟨⟨!![v 0,(v 1)⁻¹;v 1,0],by
       simp [qb,jd h2,inv_mul_cancel₀ h1]⟩,?_⟩
   ext i;fin_cases i <;> simp [Matrix.mulVec,dotProduct]
lemma vU {s:Finset P2} (hs:∀ P∈s,P.Monic/\Irreducible P) (f:P2->ℕ) (x:P2) (hx:∀ P∈s,P^f P∣x):(∏ P∈s,P^f P)∣x:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert Q t hQn ih =>
  rw [Finset.prod_insert hQn]
  have h7:IsCoprime (Q^f Q) (∏ P∈t,P^f P) :=
   (IsCoprime.prod_right fun P hP => by
    have ⟨hPm,hPi⟩:=hs P (q7 hP);have ⟨hQm,hQi⟩:=hs Q (q8 Q t)
    have h1:IsCoprime Q P:=hQi.coprime_iff_not_dvd.mpr fun hd =>
     hQn ((jy hQm hPm hPi hd hQi.not_isUnit) ▸ hP)
    exact h1.pow_right).pow_left
  exact h7.mul_dvd (hx Q (q8 Q t))
   (ih (fun P hP => hs P (q7 hP))
    (fun P hP => hx P (q7 hP)))
lemma vY {m:P2} {s:Finset P2} (hs:∀ P∈s,P.Monic/\Irreducible P) {e:P2->ℕ} (hm_fac:∏ P∈s,P^e P=m)
 {mt:ℕ->P2} (hmt_dvd:∀ t,mt t∣m) (hP_dvd_mt:∀ t,∀ P∈s,P^min (e P) t∣mt t)
 {t0:ℕ} (ht0:1<=t0) (hmt_dvd_succ:mt t0∣mt (t0+1)) {w:Fin 2->R (mt (t0+1))}
 (hw_mod:∀ i:Fin 2,zb hmt_dvd_succ (w i)=![1,0] i)
 (hP_mt_of:∀ P∈s,t0+1<=e P->P^(t0+1)∣mt (t0+1)) (he_pos:∀ P∈s,1<=e P)
 (P:s) (hPe:t0+1<=e P.1) :
 ∃ kP∈H m,(E (sM (zb ((hP_mt_of P.1 P.2 hPe).trans (hmt_dvd (t0+1)))) kP) *ᵥ ![1,0]=fun i => zb (hP_mt_of P.1 P.2 hPe) (w i))/\(∀ Q:s,Q≠P->sM (zb ((hP_dvd_mt (t0+1) Q.1 Q.2).trans (hmt_dvd (t0+1)))) kP=1):=by
 have ⟨hPm,hPi⟩:=hs P.1 P.2;have ye:P.1^(t0+1)∣mt (t0+1):=hP_mt_of P.1 P.2 hPe;have h7:P.1^(t0+1)∣m:=ye.trans (hmt_dvd (t0+1));let ya:∀ Q:s,V (R Q.1):=fun Q => if Q=P then U (za Q.1) 1*S (za Q.1) else 1;obtain ⟨g1,oe,yg⟩:ya∈(H (∏ Q∈s,Q)).map (zt s):=j7 s hs ▸ trivial;have h8:(∏ Q∈s,Q)∣m:=hm_fac ▸ qr _ _ fun Q hQ => qC Q (Nat.ne_of_gt (he_pos Q hQ))
 obtain ⟨gP,og,ys⟩:g1∈(H m).map _:=by rw [zI h8];exact oe
 set hP:=gP^(4^(t0+1));have h9:hP∈H m:=(H m).pow_mem og _
 have yi:sM (zb ((qC P.1 (succ_ne_zero t0)).trans h7)) hP=U (za P.1) 1*S (za P.1):=by
  have yz:sM (zb ((qC P.1 (succ_ne_zero t0)).trans h7)) gP=U (za P.1) 1*S (za P.1):=by have :=congrFun yg P;simp [ya] at this;rw [<- this,<- ys];ext i j;change zb ((qC P.1 (succ_ne_zero t0)).trans h7) (E gP i j)=zb (q9 id P.2) (zb h8 (E gP i j));exact (zG (q9 id P.2) h8 (E gP i j)).symm
  rw [show hP=gP^(4^(t0+1)) from rfl,QD,yz,show 4^(t0+1)=3*(4^(t0+1)/3)+1 by have :=Nat.div_add_mod (4^(t0+1)) 3;rw [ki] at this;exact this.symm,Kj,Ki,kJ (za P.1),one_pow,Qy,pow_one]
 have yj:∀ Q:s,Q≠P->sM (zb ((hP_dvd_mt (t0+1) Q.1 Q.2).trans (hmt_dvd (t0+1)))) hP=1:=fun Q hQP => by
  set r:=min (e Q.1) (t0+1);set gQ:=sM (zb ((hP_dvd_mt (t0+1) Q.1 Q.2).trans (hmt_dvd (t0+1)))) gP;have yc:r≠0:=Nat.ne_of_gt (lt_min (he_pos Q.1 Q.2) (Nat.succ_pos t0))
  have y3:sM (zb (qC Q.1 yc)) gQ=1:=by
   have y7:sM (zb (q9 id Q.2)) g1=1:=by have h:=congrFun yg Q;exact (show sM (zb (q9 id Q.2)) g1=(zt s) g1 Q from rfl).trans (by simpa [ya,hQP] using h)
   rw [<- y7,<- ys];ext i j;change zb (qC Q.1 yc) (zb ((hP_dvd_mt (t0+1) Q.1 Q.2).trans (hmt_dvd (t0+1))) (E gP i j))=zb (q9 id Q.2) (zb h8 (E gP i j));exact (zG (qC Q.1 yc) ((hP_dvd_mt (t0+1) Q.1 Q.2).trans (hmt_dvd (t0+1))) (E gP i j)).trans (zG (q9 id Q.2) h8 (E gP i j)).symm
  have hd:∀ i j,∃ x:R (Q.1^r),E gQ i j-(1:kI _) i j=mk (Q.1^r) Q.1*x:=fun i j => by
   have yb:=mE y3 i j;simp only [j8] at yb;obtain ⟨gp,oh⟩:=q5 (E gQ i j);rw [<- oh] at yb ⊢;change zb (qC Q.1 yc) (mk (Q.1^r) gp)=(1:kI (R Q.1)) i j at yb;rw [zf] at yb
   have hz:mk Q.1 (gp-(if i=j then 1 else 0))=0:=by rw [QF];fin_cases i <;> fin_cases j <;> simpa [Km] using yb
   obtain ⟨x,hx⟩:=zh.mp hz;refine ⟨mk (Q.1^r) x,?_⟩;fin_cases i <;> fin_cases j
   · change mk (Q.1^r) gp-1=_;simp only [if_true] at hx;rw [<- QB (mk (Q.1^r)),<- QF,hx,QA]
   · change mk (Q.1^r) gp-0=_;rw [Ko,show gp=Q.1*x by simpa using hx,QA]
   · change mk (Q.1^r) gp-0=_;rw [Ko,show gp=Q.1*x by simpa using hx,QA]
   · change mk (Q.1^r) gp-1=_;simp only [if_true] at hx;rw [<- QB (mk (Q.1^r)),<- QF,hx,QA]
  let M0:kI (R (Q.1^r)):=Matrix.of fun i j => (hd i j).choose
  have yv':E gQ=1+mk (Q.1^r) Q.1•M0:=by ext i j;simp only [M0,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply];exact eq_add_of_sub_eq' (hd i j).choose_spec
  obtain ⟨M',y6⟩:=kH (za (Q.1^r)) (mk (Q.1^r) Q.1) (2*(t0+1)) M0
  have yx:r<=2^(2*(t0+1)):=by have :=Nat.le_of_lt (Nat.lt_two_pow_self (n:=t0+1));have :=pow_le_pow_right (n:=2) (by omega) (by omega:t0+1<=2*(t0+1));omega
  rw [show hP=gP^(4^(t0+1)) from rfl,QD];refine Y ?_;change E gQ^(4^(t0+1))=1
  rw [yv',<- (show 2^(2*(t0+1))=4^(t0+1) by rw [Ki];norm_num),y6,show mk (Q.1^r) Q.1^(2^(2*(t0+1)))=0 by rw [<- QD,zh];exact qK Q.1 yx];ext i j;simp
 have yn:∃ aP cP:R (P.1^(t0+1)),zb ye (w 0)=1+mk (P.1^(t0+1)) P.1^t0*aP/\zb ye (w 1)=mk (P.1^(t0+1)) P.1^t0*cP:=by
  have yk:=hw_mod 0;have yl:=hw_mod 1;obtain ⟨w0p,yt⟩:=q5 (w 0);obtain ⟨w1p,yu⟩:=q5 (w 1);rw [<- yt] at yk;rw [<- yu] at yl
  have yf:P.1^t0∣mt t0:=by have h:=hP_dvd_mt t0 P.1 P.2;rwa [Qh (by omega)] at h
  obtain ⟨a0,y8⟩:=yf.trans (zA.mp ((by simpa [zf] using yk:mk (mt t0) w0p=1).trans (QB _).symm));obtain ⟨c0,oa⟩:=yf.trans (zh.mp (by simpa [zf] using yl))
  exact ⟨mk (P.1^(t0+1)) a0,mk (P.1^(t0+1)) c0,by rw [<- yt,zf,show w0p=1+P.1^t0*a0 by linear_combination y8,Qz,QB,QA,QD],by rw [<- yu,zf,oa,QA,QD]⟩
 obtain ⟨aP,cP,y9,ob⟩:=yn;have yd:=zI h7;rw [v6 hPm hPi (t0+1) (by omega)] at yd;obtain ⟨zP,y5,yr⟩:U (za (P.1^(t0+1))) (mk (P.1^(t0+1)) P.1^t0*aP)∈(H m).map (sM (zb h7)):=yd ▸ trivial;obtain ⟨xP,y4,yq⟩:L (za (P.1^(t0+1))) (mk (P.1^(t0+1)) P.1^t0*(aP+cP))∈(H m).map (sM (zb h7)):=yd ▸ trivial;let kP:=(hP*zP*hP⁻¹*zP⁻¹)*(hP*xP*hP⁻¹*xP⁻¹)
 refine ⟨kP,(H m).mul_mem ((H m).mul_mem ((H m).mul_mem ((H m).mul_mem h9 y5) ((H m).inv_mem h9)) ((H m).inv_mem y5)) ((H m).mul_mem ((H m).mul_mem ((H m).mul_mem h9 y4) ((H m).inv_mem h9)) ((H m).inv_mem y4)),?_,fun Q hQP => by simp only [kP,QA,QE,yj Q hQP];simp⟩
 have yh:sM (zb (qC P.1 (succ_ne_zero t0))) (sM (zb h7) hP)=U (za P.1) 1*S (za P.1):=by rw [<- yi];ext i j;change zb (qC P.1 (succ_ne_zero t0)) (zb h7 (E hP i j))=zb ((qC P.1 (succ_ne_zero t0)).trans h7) (E hP i j);exact zG (qC P.1 (succ_ne_zero t0)) h7 (E hP i j)
 have yo:sM (zb h7) kP=zg P.1 (t0+1) (by omega) aP (aP+cP) cP:=by simp only [kP,QA,QE,yr,yq];rw [ks (P:=P.1) (t:=t0) (by omega) aP yh,kr (P:=P.1) (t:=t0) (by omega) (aP+cP) yh,zW];exact z6 (by omega) (by simp only [Qt]) (by simp only [Qz,Qu]) (by simp only [Qz];rw [<- Qr,zc (za P.1),Qu])
 rw [yo];ext i;fin_cases i <;> simp [mulVec,dotProduct,y9,ob]
lemma prim_transitive (m:P2) (hm:m.Monic) : ∀ u∈PrimSet m,∀ v∈PrimSet m,∃ w:List P2,(∀ q∈w,q.natDegree=1\/q.natDegree=2)/\primWalk m w u=v:=by
 classical
 refine vu hm ?_
 set s:=(normalizedFactors m).toFinset
 have hs:∀ P∈s,P.Monic/\Irreducible P:=fun P hP => by have y8:=UniqueFactorizationMonoid.irreducible_of_normalized_factor P (qn.mp hP);exact ⟨(zy P.leadingCoeff).resolve_left (QK.mpr y8.ne_zero),y8⟩
 let e (P:P2):ℕ:=(normalizedFactors m).count P;have yh:∏ P∈s,P^e P=m:=eq_of_monic_of_associated (monic_prod_of_monic s _ fun P hP => (hs P hP).1.pow _) hm (by rw [<- Finset.prod_multiset_count];exact q2 hm.ne_zero);let mt (t:ℕ):P2:=∏ P∈s,P^min (e P) t;have h7:∀ t,mt t∣m:=fun t => yh ▸ qr _ _ fun P _ => qK P (Nat.min_le_left _ _);have ya:∀ t,mt t∣mt (t+1):=fun t => qr _ _ fun P _ => qK P (min_le_min_left _ (Nat.le_succ t));have h8:∀ t,∀ P∈s,P^min (e P) t∣mt t:=fun t P hP => q9 (fun P => P^min (e P) t) hP
 have yv:∀ t:ℕ,1<=t->∀ v:Fin 2->R (mt t),(∃ x y:R (mt t),x*v 0+y*v 1=1)->∃ g∈H m,E (sM (zb (h7 t)) g) *ᵥ ![1,0]=v:=by
  intro t ht;induction t with
  | zero => omega
  | succ n ih =>
   cases n with
   | zero =>
    intro v ⟨x,y,yy⟩
    have ye:mt 1=∏ P∈s,P:=qg rfl fun P hP => by have o5:1<=e P:=qo.mpr (qn.mp hP);simp [Qh o5]
    have yw:∀ P:s,∃ gP:V (R P.1),E gP *ᵥ ![1,0]=fun i => zb (ye ▸ q9 id P.2) (v i):=fun P => by have ⟨_,oa⟩:=hs P.1 P.2;have : (sP P.1).IsMaximal:=q4 oa;let : Field (R P.1):=field (sP P.1);let π:=zb (ye ▸ q9 id P.2);exact vF (za P.1) _ ⟨π x,π y,by simpa [Qz,QA] using congrArg π yy⟩
    choose gP hgP using yw
    obtain ⟨g1,o6,y3⟩:(fun P:s => gP P)∈(H (∏ P∈s,P)).map (zt s):=j7 s hs ▸ trivial
    obtain ⟨g,hg,ot⟩:g1∈(H m).map _:=by rw [zI (ye ▸ h7 1)];exact o6
    refine ⟨g,hg,funext fun i => ?_⟩
    obtain ⟨lp,yr⟩:=q5 ((E (sM (zb (h7 1)) g) *ᵥ ![1,0]) i);obtain ⟨rp,yu⟩:=q5 (v i);rw [<- yr,<- yu,zA,ye]
    simpa using vU hs (fun _ => 1) (lp-rp) fun P hP => by
     rw [pow_one,<- zA];have oa:=congrFun (hgP ⟨P,hP⟩) i;have y4:=congrFun y3 ⟨P,hP⟩;have yc:=congrArg (zb (ye ▸ q9 id hP)) yr;have yb:=congrArg (zb (ye ▸ q9 id hP)) yu;rw [zf] at yc yb;rw [show mk P lp=_ from yc,show mk P rp=_ from yb,<- oa,<- y4,<- ot]
     have oc:∀ r c:Fin 2,zb (ye ▸ q9 id hP) (zb (h7 1) (E g r c))=zb (q9 id hP) (zb (ye ▸ h7 1) (E g r c)):=fun r c => by obtain ⟨xp,yx⟩:=q5 (E g r c);rw [<- yx];simp
     fin_cases i <;> (simp only [Matrix.mulVec,dotProduct,sum_univ_two,cons_val_zero,cons_val_one,Qx,Qv,Qt,j8];exact oc _ 0)
   | succ k =>
    set t0:=k+1;intro v ⟨x,y,yy⟩;let πs:=zb (ya t0);obtain ⟨g,hg,oe⟩:=ih (by omega) (fun i => πs (v i)) ⟨πs x,πs y,by simpa [Qz,QA] using congrArg πs yy⟩;set yf:=sM (zb (h7 (t0+1))) g;let w:Fin 2->R (mt (t0+1)):=E yf⁻¹ *ᵥ v
    have yl:∀ i:Fin 2,πs (w i)=![1,0] i:=fun i => by
     have oc:∀ r c:Fin 2,πs (zb (h7 (t0+1)) (E g r c))=zb (h7 t0) (E g r c):=fun r c => by obtain ⟨xp,yx⟩:=q5 (E g r c);rw [<- yx];simp [πs]
     have : (fun j => πs (w j))=E (sM (zb (h7 t0)) g)⁻¹ *ᵥ (fun j => πs (v j)):=by ext j;fin_cases j <;> simp [w,yf,mulVec,dotProduct,zu (za _),j8,oc]
     rw [congrFun this i,<- oe,mulVec_mulVec,<- zE,qO,jV,one_mulVec]
    have h9:∀ P∈s,t0+1<=e P->P^(t0+1)∣mt (t0+1):=fun P yk yd => by have h:=h8 (t0+1) P yk;rwa [Qh yd] at h
    have y0:∀ P∈s,1<=e P:=fun P hP => qo.mpr (qn.mp hP);let yz:=s.filter fun P => t0+1<=e P
    have oj:∀ (u:Finset P2) (hsub:u ⊆ yz),∃ k∈H m,(∀ (P:P2) (hPu:P∈u),E (sM (zb ((h9 P (qB.mp (hsub hPu)).1 (qB.mp (hsub hPu)).2).trans (h7 (t0+1)))) k) *ᵥ ![1,0]=fun i => zb (h9 P (qB.mp (hsub hPu)).1 (qB.mp (hsub hPu)).2) (w i))/\(∀ Q:s,Q.1 ∉ u->sM (zb ((h8 (t0+1) Q.1 Q.2).trans (h7 (t0+1)))) k=1):=fun u => by
     induction u using Finset.induction_on with
     | empty => intro _;exact ⟨1,(H m).one_mem,by simp,fun Q _ => QB _⟩
     | @insert R0 u hPu ihu =>
      intro hsub;obtain ⟨ku,o9,yq,yj⟩:=ihu (fun x hx => hsub (q7 hx));have ⟨yk,yd⟩:=qB.mp (hsub (q8 R0 u));obtain ⟨kP,o8,yo,yi⟩:=vY hs yh h7 h8 (by omega) (ya t0) yl h9 y0 ⟨R0,yk⟩ yd
      have yg:∀ {d1 d2:P2} (_:d1=d2) (h1:d1∣m) (h2:d2∣m) (x:V (R m)),sM (zb h1) x=1->sM (zb h2) x=1:=by rintro d1 d2 rfl _ _ _ hx;exact hx
      refine ⟨kP*ku,(H m).mul_mem o8 o9,fun R' hR' => ?_,fun Q hQ => by rw [QA,yi Q (fun he => hQ (by rw [congrArg val he];exact q8 R0 u)),yj Q (fun h => hQ (q7 h)),Qx]⟩
      rcases K2.mp hR' with rfl | hRu
      · rw [QA,yg (congrArg (R'^·) (Qh yd)) _ _ ku (yj ⟨R',yk⟩ hPu),Qx];exact yo
      · have ⟨ob,op⟩:=qB.mp (hsub (q7 hRu));have om:(⟨R',ob⟩:s)≠⟨R0,yk⟩:=fun he => hPu (by have od:R'=R0:=congrArg val he;rwa [<- od]);rw [QA,yg (congrArg (R'^·) (Qh op)) _ _ kP (yi ⟨R',ob⟩ om),Qy];exact yq R' hRu
    obtain ⟨x0,y5,y6,y7⟩:=oj yz (Finset.Subset.refl _)
    have oh:E (sM (zb (h7 (t0+1))) x0) *ᵥ ![1,0]=w:=by
     ext i;obtain ⟨lp,yr⟩:=q5 ((E (sM (zb (h7 (t0+1))) x0) *ᵥ ![1,0]) i);obtain ⟨rp,yu⟩:=q5 (w i);rw [<- yr,<- yu,zA]
     refine vU hs (fun P => min (e P) (t0+1)) (lp-rp) fun P hP => ?_;rw [<- zA]
     have yc:=congrArg (zb (h8 (t0+1) P hP)) yr;have yb:=congrArg (zb (h8 (t0+1) P hP)) yu;rw [zf] at yc yb;rw [yc,yb]
     by_cases yd:t0+1<=e P
     · have ym:∀ {d1 d2:P2} (_:d1=d2) (h1:d1∣mt (t0+1)) (h2:d2∣mt (t0+1)) (h1m:d1∣m) (h2m:d2∣m),(E (sM (zb h2m) x0) *ᵥ ![1,0]) i=zb h2 (w i)->zb h1 ((E (sM (zb (h7 (t0+1))) x0) *ᵥ ![1,0]) i)=zb h1 (w i):=by
        rintro d1 d2 rfl h1 h2 h1m h2m hval;rw [<- hval];fin_cases i <;> (obtain ⟨xp,yx⟩:=q5 (E x0 _ 0);simp only [mulVec,dotProduct,sum_univ_two,cons_val_zero,cons_val_one,Qx,Qv,Qt,j8];rw [<- yx];simp)
       exact ym (congrArg (P^·) (Qh yd)) _ _ ((h8 (t0+1) P hP).trans (h7 (t0+1))) _ (congrFun (y6 P (qB.mpr ⟨hP,yd⟩)) i)
     · have ho:=y7 ⟨P,hP⟩ (fun h => yd (qB.mp h).2)
       have o4:zb (h8 (t0+1) P hP) (w i)=![1,0] i:=by have yn:P^min (e P) (t0+1)∣mt t0:=(qK P (by omega:min (e P) (t0+1)<=min (e P) t0)).trans (h8 t0 P hP);have h1:=congrArg (zb yn) (yl i);rw [zG yn (ya t0) (w i)] at h1;change zb (yn.trans (ya t0)) (w i)=![1,0] i;rw [h1];fin_cases i <;> simp
       rw [o4];fin_cases i <;> [have ys:=mE ho 0 0;have ys:=mE ho 1 0] <;> simp only [j8,jV,qX,Matrix.one_apply_ne (by decide:(1:Fin 2)≠0)] at ys <;> (simp only [mulVec,dotProduct,sum_univ_two,cons_val_zero,cons_val_one,Qx,Qv,Qt,j8];exact (zG (h8 (t0+1) P hP) (h7 (t0+1)) (E x0 _ 0)).trans ys)
    refine ⟨g*x0,(H m).mul_mem hg y5,?_⟩
    rw [QA,zE,<- mulVec_mulVec,oh];change E yf *ᵥ (E yf⁻¹ *ᵥ v)=v;rw [mulVec_mulVec,<- zE,qN,jV,one_mulVec]
 set T:=max 1 (s.sup e)
 have oy:mt T=m:=by dsimp [mt];rw [<- yh];exact qg rfl fun P hP => by rw [Nat.min_eq_left ((le_sup hP).trans (le_max_right _ _))]
 intro v ⟨x,y,yy⟩;let π:=zb (h7 T);obtain ⟨g,hg,o7⟩:=yv T (le_max_left _ _) (fun i => π (v i)) ⟨π x,π y,by simpa [Qz,QA] using congrArg π yy⟩;refine ⟨g,hg,funext fun i => ?_⟩;obtain ⟨gp,ou⟩:=q5 ((E g *ᵥ ![1,0]) i);obtain ⟨vp,o3⟩:=q5 (v i);rw [<- ou,<- o3,zA,<- oy,<- zA,<- (by rw [<- ou];exact zf (h7 T) gp:π ((E g *ᵥ ![1,0]) i)=mk (mt T) gp),<- (by rw [<- o3];exact zf (h7 T) vp:π (v i)=mk (mt T) vp),<- congrFun o7 i];fin_cases i <;> simp [π,Matrix.mulVec,dotProduct,j8]
end Stage12
end Sec3D
end Sec3
theorem sec3_props:Sec3Props :=
 ⟨Sec3.tendsto_L_C0,Sec3.Sec3D.prim_transitive,Sec3.prim_aperiodic,Sec3.doeblin_tendsto_zero⟩
namespace Sec4
open Finset
noncomputable section
abbrev G:=ZMod 2
abbrev B1:=@coeff_eq_zero_of_natDegree_lt
abbrev T:=@coeff_add
abbrev I:=@if_pos
abbrev J:=@if_neg
abbrev B5:=@coeff_C_mul
abbrev B6:=@natDegree_X_pow
abbrev B7:=@add_zero
abbrev B8:=@natDegree_mul
abbrev B9:=@modByMonic_add_div
abbrev Ba:=@add_assoc
abbrev Bb:=@mul_comm
abbrev Bc:=@natDegree_eq_of_le_of_coeff_ne_zero
abbrev Bd:=@monic_X_pow
abbrev Be:=@div_modByMonic_unique
abbrev Bf:=@natDegree_mul_le
abbrev Bg:=@mul_zero
abbrev Bh:=@lt_of_le_of_lt
abbrev Bj:=@pow_ne_zero
abbrev Bk:=@leadingCoeff_ne_zero
abbrev Bl:=@mem_singleton
abbrev Bm:=@zero_mul
abbrev Bn:=@X_ne_zero
abbrev Bp:=@congrArg
abbrev Bq:=@natDegree_X
abbrev Br:=@lt_of_lt_of_le
abbrev Bs:=@mem_image
abbrev Bt:=@degree_eq_natDegree
abbrev Bu:=@zero_add
abbrev Bv:=@sum_eq_zero
abbrev Bw:=@mul_sum
abbrev Bx:=@sum_eq_single
abbrev By:=@sum_comm
abbrev Bz:=@sum_const
abbrev C0:=@nsmul_eq_mul
abbrev C1:=@sum_nonneg
abbrev C2:=@sum_subset
abbrev C3:=@single_le_sum
abbrev C4:=@le_natDegree_of_ne_zero
abbrev C5:=@mul_assoc
abbrev C6:=@mul_one
abbrev C7:=@one_mul
abbrev C8:=@map_zero
abbrev C9:=@map_one
abbrev Ca:=@map_add
abbrev Cb:=@pow_one
abbrev Cd:=@monic_X
abbrev Ce:=@natDegree_one
abbrev Cf:=@coeff_X_pow
abbrev Cg:=@mul_ne_zero
abbrev Ch:=@card_erase_of_mem
abbrev Cj:=@mem_erase
abbrev Ck:=@mem_insert
abbrev Cl:=@mem_union_left
abbrev Cm:=@sum_add_distrib
abbrev Cp:=@inv_mul_cancel₀
abbrev Cq:=@zpow_neg
abbrev Cr:=@zpow_natCast
abbrev Cs:=@zpow_add₀
abbrev Ct:=@add_left_cancel
abbrev Cu:=@le_antisymm
abbrev Cv:=@le_trans
abbrev Cw:=@coeff_zero
abbrev Cx:=@mem_range
abbrev Cy:=@filter_subset
abbrev E0:=@sum_le_sum
abbrev E1:=@zpow_pos
abbrev E3:=@card_le_card
abbrev E4:=@add_comm
abbrev E5:=@congrFun
abbrev E6:=@sum_mul
abbrev E7:=@sum_product
abbrev E8:=@mem_coe
abbrev E9:=@zpow_neg_one
abbrev Ea:=@natDegree_le_iff_coeff_eq_zero
abbrev Eb:=@abs_nonneg
abbrev Ec:=@abs_mul
abbrev Ed:=@sum_coe_sort
abbrev Ee:=@mem_image_of_mem
abbrev Ef:=@mul_nonneg
abbrev Eg:=@mul_pos
abbrev Eh:=@coeff_X
abbrev Ej:=@coeff_X_pow_mul'
abbrev Ek:=@natDegree_zero
abbrev El:=@natDegree_add_eq_left_of_natDegree_lt
abbrev Em:=@WithBot.bot_lt_coe
abbrev En:=@WithBot.coe_lt_coe
abbrev Ep:=@mem_filter
abbrev Er:=@mem_product
abbrev Es:=@mem_union
abbrev Et:=@abs_sum_le_sum_abs
abbrev Eu:=@le_add_of_nonneg_right
abbrev Ev:=@disjoint_left
abbrev Ew:=@Function.Injective
abbrev Ex:=@Prod.mk.inj
abbrev Ey:=@one_ne_zero
abbrev Ez:=@Subtype.ext
abbrev H0:=@add_mul
abbrev H1:=@mul_add
abbrev H2:=@Classical.arbitrary
abbrev H3:=@card_image_of_injective
abbrev H4:=@zero_ne_one
abbrev H5:=@Prod.ext
abbrev H6:=@dif_pos
abbrev H7:=@dvd_mul_of_dvd_left
abbrev H8:=@Finset.Nat.sum_antidiagonal_eq_sum_range_succ
abbrev H9:=@Fin.one_eq_zero_iff
abbrev Ha:=@AddSubgroup.subset_closure
abbrev Hb:=@Nat.strong_induction_on
abbrev Hc:=@Nat.sub_self
abbrev Hd:=@Fintype.sum_prod_type'
abbrev He:=@Fintype.sum_prod_type
abbrev Hf:=@true_and
abbrev Hg:=@if_congr
abbrev Hh:=@add_right_comm
abbrev Hj:=@le_rfl
abbrev Hk:=@Nat.cast_pow
abbrev Hl:=@Nat.cast_ofNat
abbrev Hm:=@mem_univ
abbrev Hn:=letters1
abbrev Hp:=letters2
lemma Ip {P:Prop} [Decidable P] {α:Sort*} {a b:α} (h:P:=by omega):(if P then a else b)=a:=if_pos h
lemma In {P:Prop} [Decidable P] {α:Sort*} {a b:α} (h:¬P:=by omega):(if P then a else b)=b:=if_neg h
lemma Sc {α β:Type*} [AddCommMonoid β] {s:Finset α} {f g:α→ β} (h:∀ x∈s,f x=g x):∑ x∈s,f x=∑ x∈s,g x:=sum_congr rfl h
lemma Au {α:Type*} [Fintype α] {x:α} {P:Prop}:x∉univ→ P:=λ h=>absurd (mem_univ x) h
abbrev E:=(G)[X]
abbrev P3:=E×E
lemma L1h {q:E} (h:q∈letters1:=by simp[letters1]):q∈letters1∨q∈letters2:=.inl h
lemma L2h {q:E} (h:q∈letters2:=by simp[letters2]):q∈letters1∨q∈letters2:=.inr h
lemma Cz {p:E} {j:ℕ} (h:p.natDegree < j:=by omega):p.coeff j=0:=coeff_eq_zero_of_natDegree_lt h
lemma Cn {p:E} (h:p.Monic):p.coeff p.natDegree=1:=h.coeff_natDegree
lemma Mo {p:E} {d:ℕ} (hd:p.natDegree=d) (hc:p.coeff d=1):p.Monic:=by rw[Monic,leadingCoeff,hd,hc]
lemma Sa {a b:ℕ}:a+b-b=a:=Nat.add_sub_cancel a b
lemma Sb {a b:ℕ} (h:b ≤ a:=by omega):a-b+b=a:=Nat.sub_add_cancel h
lemma Rl {a b:Prop} (h:a∨b) (na:¬a):b:=h.resolve_left na
abbrev H:=polysLt
lemma G1 (x:G):x=0∨x=1:=by fin_cases x;exact .inl rfl;exact .inr rfl
lemma G2 (x:G):x+x=0:=by fin_cases x;rfl;exact (by rfl:(1:G)+1=0)
lemma G3 (p:E):p+p=0:=by ext i;simp[G2]
lemma G4 (p q:E):p+(p+q)=q:=by rw[←Ba,G3,Bu]
lemma G5 (p q:E):(q+p)+p=q:=by rw[Ba,G3,B7]
lemma G6 (p q:E):p+(q+p)=q:=by rw[E4 q,G4]
lemma G7 {p q:E} (h:p+q=0):p=q:=by simpa[G5] using Bp (·+q) h
lemma G8 (p m:E):p %ₘ m=p+m*(p/ₘm):=by have h:=Bp (·+m*(p/ₘm)) (B9 p m);rwa[G5] at h
lemma G9 {p:E} (e:p≠0):p.Monic:=(G1 p.leadingCoeff).resolve_left (Bk.mpr e)
lemma Ga (x y:G):chi (x+y)=chi x*chi y:=by rcases G1 x with rfl|rfl<;>rcases G1 y with rfl|rfl<;>simp[chi,G2]
lemma Gb (x:G):|chi x|=1:=by rcases G1 x with rfl|rfl<;>simp[chi]
lemma Gc (g:G→ ℝ) (a:G):∑ x:G,g (x+a)=g 0+g 1:=by
 have e:(univ:Finset (G))={0,1}:=by ext x;simp only[Hm,Ck,Bl,true_iff];exact G1 x
 rw[e,sum_pair H4]
 rcases G1 a with rfl|rfl<;>simp[G2,E4]
lemma Gd {p q:E} (e:p.Monic) (hq:q=0∨q.natDegree < p.natDegree):(p+q).Monic∧(p+q).natDegree=p.natDegree:=by
 rcases hq with rfl|a0;· simp[e]
 by_cases h:q=0;· simp[h,e]
 exact ⟨e.add_of_left (by rw[Bt h,Bt e.ne_zero];exact En.mpr a0),El a0⟩
lemma Ge {p q:E} (hq:q.Monic) (h:∀ j ≥ q.natDegree,p.coeff j=0):p.degree < q.degree:=by
 by_cases e:p=0;· rw[e,degree_zero,Bt hq.ne_zero];exact Em _
 rw[Bt e,Bt hq.ne_zero];exact En.mpr (by by_contra hg;exact Bk.mpr e (h p.natDegree (Nat.le_of_not_lt hg)))
lemma Gf {p m:E} (h:m.Monic):p %ₘ m=0∨(p %ₘ m).natDegree < m.natDegree:=by
 by_cases e:p %ₘ m=0;· exact .inl e
 exact .inr (natDegree_modByMonic_lt p h (by intro h1;rw[h1] at e;simp at e))
lemma Gg (k:ℕ) (θ:Fin k→ G) (j:ℕ):(polyOfTheta k θ).coeff j=if h:j < k then θ ⟨k-1 - j,by omega⟩ else 0:=by
 unfold polyOfTheta;rw[finsetSum_coeff]
 by_cases hj:j < k
 · rw[H6 hj,Bx (⟨k-1 - j,by omega⟩:Fin k)]
   · rw[B5,Cf,I (by dsimp;omega),C6]
   · intro i _ hi;rw[B5,Cf,J (λe=>hi (Fin.ext (by dsimp;omega))),Bg]
   · exact Au
 · rw[dif_neg hj];exact Bv λi _=>by
     rw[B5,Cf,In,Bg]
lemma Gh (k:ℕ) (p:E):p∈H k↔∀ j ≥ k,p.coeff j=0:=by
 refine ⟨λh j hj=>?_,λe=>Bs.mpr ⟨thetaOfPoly k p,Hm _,?_⟩⟩
 · rcases Bs.mp h with ⟨θ,_,rfl⟩;rw[Gg,dif_neg (by omega)]
 · ext j;rw[Gg];split_ifs with hj
   · unfold thetaOfPoly;dsimp;congr 1;omega
   · exact (e j (by omega)).symm
lemma Y (k:ℕ) (p:E):p∈H k↔p=0∨p.natDegree < k:=by
 rw[Gh];constructor
 · intro h;by_cases e:p=0;· exact .inl e
   right;by_contra hg;exact Bk.mpr e (h p.natDegree (Nat.le_of_not_lt hg))
 · rintro (rfl|hlt) j hj;· simp
   exact Cz
lemma Gk {p q:E} (e:q.Monic) (h:p∈H q.natDegree):p.degree < q.degree:=Ge e ((Gh _ p).mp h)
lemma Gl {k:ℕ} {p q:E} (hp:p∈H k) (h:q∈H k):p+q∈H k:=(Gh k _).mpr λj e=>by
 simp[(Gh k p).mp hp j e,(Gh k q).mp h j e]
lemma Gm {k l:ℕ} (h:k ≤ l) {p:E} (e:p∈H k):p∈H l:=(Gh l p).mpr λj hj=>(Gh k p).mp e j (by omega)
lemma Lp {k l:ℕ} {p:E} (h:p∈H k) (g:k ≤ l:=by omega):p∈H l:=Gm g h
lemma Pd {k:ℕ} {p:E} (h:p∈H k):p=0∨p.natDegree < k:=(Y k p).mp h
lemma Mp {k:ℕ} {p:E} (h:p=0∨p.natDegree < k):p∈H k:=(Y k p).mpr h
lemma Pl {k:ℕ} {p:E} (h:p.natDegree < k:=by omega):p∈H k:=Mp (.inr h)
lemma Pi {k:ℕ} {p:E} (h:p∈H k):∀ j ≥ k,p.coeff j=0:=(Gh k p).mp h
lemma Mz {k:ℕ} {p:E} (h:p∈H k) (j:ℕ) (g:j ≥ k:=by omega):p.coeff j=0:=Pi h j g
lemma Gn {u v:E} {a b:ℕ} (h:u∈H a) (e:v∈H b):u*v∈H (a+b):=by
 rw[Y] at h e ⊢
 rcases h with rfl|h1;· exact .inl (Bm _)
 rcases e with rfl|h2;· exact .inl (Bg _)
 exact .inr (Bh Bf (by omega))
lemma Gp (k:ℕ):Ew (polyOfTheta k):=λa b h=>by
 ext i;have:=Bp (λp:E=>p.coeff (k-1 - i.val)) h;rw[Gg,Gg,H6 (by omega),H6 (by omega)] at this;have e:(⟨k-1 - (k-1 - i.val),by omega⟩:Fin k)=i:=Fin.ext (by dsimp;omega);rwa[e] at this
lemma Gq (k:ℕ):(H k).card=2^k:=by change (polysLt k).card=2^k;unfold polysLt;rw[H3 _ (Gp k)];simp[ZMod.card]
lemma Gr:H 0={0}:=by ext p;rw[Y,Bl];exact ⟨λh=>h.resolve_right (by omega),.inl⟩
lemma Gs:H 1={0,1}:=by
 ext p;simp only[Y,Ck,Bl];refine ⟨λh=>?_,λh=>by rcases h with rfl|rfl<;>[left;right]<;>simp⟩
 rcases h with rfl|h;· exact .inl rfl
 have e:p=C (p.coeff 0):=eq_C_of_natDegree_eq_zero (by omega)
 rcases G1 (p.coeff 0) with h0|h1
 · left;rw[e,h0,C8]
 · right;rw[e,h1,C9]
lemma Gt:monicLt 0=∅:=by ext m;rw[monicLt,show polysLt 0=H 0 from rfl,Gr,Ep,Bl];exact ⟨λ ⟨h,hm⟩=>False.elim (not_monic_zero (h▸hm)),λh=>False.elim (notMem_empty m h)⟩
lemma Gu (M:ℕ) (m:E):m∈monicLt M↔m.Monic∧m.natDegree < M:=by simp only[monicLt,Ep,Y];exact ⟨λ ⟨h,hm⟩=> ⟨hm,Rl h (λe=>not_monic_zero (e▸hm))⟩,λ ⟨hm,hl⟩=> ⟨.inr hl,hm⟩⟩
lemma Gv (m a:E):a∈coprimeLt m↔a∈H m.natDegree∧IsCoprime a m:=by simp[coprimeLt]
lemma Gw {m x:E} (e:m.Monic) (h:x∈H m.natDegree):x %ₘ m=x:=(modByMonic_eq_self_iff e).mpr (Gk e h)
lemma Gx {m x:E} (e:m.Monic):x %ₘ m∈H m.natDegree:=Mp (Gf e)
lemma Gy {p q m:E} (e:m.Monic):(p+m*q) %ₘ m=p %ₘ m:=(Be (p/ₘm+q) (p %ₘ m) e
   ⟨by rw[H1,←Ba,B9],Gk e (Gx e)⟩).2
lemma Gz {a p m:E} (e:m.Monic):(a*(p %ₘ m)) %ₘ m=(a*p) %ₘ m:=by conv_rhs=>rw[←B9 p m,H1,show a*(m*(p/ₘm))=m*(a*(p/ₘm)) by ring,Gy e]
lemma J0 (x y m:E) (e:m.Monic):(x+y) %ₘ m=(x %ₘ m+y %ₘ m) %ₘ m:=by
 conv_lhs=>rw[←B9 x m,←B9 y m]
 rw[show (x %ₘ m+m*(x/ₘm))+(y %ₘ m+m*(y/ₘm))=(x %ₘ m+y %ₘ m)+m*(x/ₘm+y/ₘm) by ring,Gy e]
lemma J1 (p:E) (k i:ℕ):(p*X^k).coeff i=if k ≤ i then p.coeff (i-k) else 0:=by rw[Bb,Ej]
lemma J2 (p:E) (i:ℕ):(X*p).coeff i=if 1 ≤ i then p.coeff (i-1) else 0:=by simpa using Ej p 1 i
lemma J3 (p:E) (k i:ℕ):(p/ₘX^k).coeff i=p.coeff (i+k):=by have e:=Bp (λf:E=>f.coeff (i+k)) (B9 p (X^k));rw[T,coeff_X_pow_mul] at e;have h:(p %ₘ X^k).coeff (i+k)=0:=(Gh k _).mp (by simpa[B6] using Gx (x:=p) (Bd k)) _ (by omega);rwa[h,Bu] at e
lemma J4 (p q:E) (k:ℕ):(p+q)/ₘX^k=p/ₘX^k+q/ₘX^k:=by ext i;simp[J3]
lemma J5 (p:E) (k:ℕ):(p*X^k)/ₘX^k=p:=by ext i;simp[J3,coeff_mul_X_pow]
lemma J6 (p u:E) {k:ℕ} (e:u∈H k):(p*X^k+u)/ₘX^k=p:=by rw[J4,J5];convert B7 p;ext i;rw[J3,Cw];exact (Gh k u).mp e _ (by omega)
lemma J7 (p:E) (k:ℕ):(p/ₘX^k)*X^k+p %ₘ X^k=p:=by rw[E4,Bb];exact B9 p (X^k)
lemma J8 (p:E) (a b:ℕ):(p/ₘX^a)/ₘX^b=p/ₘX^(a+b):=by ext i;simp only[J3];congr 1;omega
lemma J9 {p:E} {d k:ℕ} (hp:p.Monic) (hd:p.natDegree=d) (hk:k ≤ d):(p/ₘX^k).Monic∧(p/ₘX^k).natDegree=d-k:=by
 have h:(p/ₘX^k).coeff (d-k)=1:=by rw[J3,Sb,←hd,Cn hp]
 have e:(p/ₘX^k).natDegree=d-k:=Bc
  (Ea.mpr λj hj=>by rw[J3];exact Cz)
  (by rw[h];exact Ey)
 exact ⟨Mo e h,e⟩
lemma Ja (q p:E) (k:ℕ):(q*p)/ₘX^(k+q.natDegree)=(q*(p/ₘX^k))/ₘX^q.natDegree:=by
 ext i;simp only[J3]
 conv_lhs=>rw[←J7 p k,H1,T]
 have h:(q*(p %ₘ X^k)).coeff (i+(k+q.natDegree))=0:=by
  by_cases e:q=0;· simp[e]
  rcases (Y k _).mp (by simpa[B6] using Gx (x:=p) (Bd k)) with h0|hl
  · simp[h0]
  · exact B1 (Bh Bf (by omega))
 rw[h,B7,show q*(p/ₘX^k*X^k)=(q*(p/ₘX^k))*X^k by ring,J1,Ip];congr 1;omega
def mD (d:ℕ):Finset E:=(H d).image λr=>X^d+r
lemma Jb (d:ℕ) (p:E):p∈mD d↔p.Monic∧p.natDegree=d:=by
 refine ⟨λhp=>?_,λ ⟨hm,hd⟩=>Bs.mpr ⟨p+X^d,?_,by rw[G6]⟩⟩
 · rcases Bs.mp hp with ⟨r,e,rfl⟩
   simpa[B6] using Gd (Bd d) (by simpa[B6] using (Y d r).mp e)
 · rw[Gh];intro j hj;rw[T,Cf]
   by_cases h:j=d
   · subst h;simp[←hd,hm.coeff_natDegree,G2]
   · simp[B1 (by omega:p.natDegree < j),h]
lemma Jc (d:ℕ):(mD d).card=2^d:=by unfold mD;rw[H3 _ (λ _ _=>Ct),Gq]
lemma Jd {b q:E} {M r:ℕ} (h:b∈H M) (hM:M ≤ r):(b*q).coeff (r-1)=∑ j∈range M,b.coeff j*q.coeff (r-1 - j):=by
 rw[coeff_mul,H8 (λi j=>b.coeff i*q.coeff j)]
 symm;refine C2 (range_mono (by omega)) λj _ e=>by
  rw[(Gh M b).mp h j (Nat.le_of_not_lt (by simpa[Cx] using e)),Bm]
lemma Je {K n M:ℕ} {b p:E}
 (e:b∈H M) (hK:M ≤ K) (hn:K ≤ n):(b*p).coeff (n-1)=(b*(p/ₘX^(n-K))).coeff (K-1):=by
 rw[Jd e (by omega),Jd e hK]
 exact Sc λj h=>by
  have:=Cx.mp h;rw[J3];congr 2;omega
lemma Jf (n:ℕ) (hn:1 ≤ n) (f p:E):pair n (thetaOfPoly n f) p=(f*p).coeff (n-1):=by
 unfold pair thetaOfPoly;rw[coeff_mul,H8 (λi j=>f.coeff i*p.coeff j)];symm;refine sum_nbij (λi=>(⟨n-1 - i,by omega⟩:Fin n))
  (λ _ _=>Hm _)
  (λi1 h1 i2 h2 e=>by
   have:=Cx.mp h1;have:=Cx.mp h2;have h:=Bp Fin.val e;dsimp only at h;omega)
  (λi _=> ⟨n-1 - i.val,Cx.mpr (by have:=i.isLt;omega),Fin.ext (by dsimp only;have:=i.isLt;omega)⟩)
  (λi hi=>by have:=Cx.mp hi;dsimp only;congr 2;omega)
lemma Jg {M:ℕ} {m a b:E} (h:(m,a,b)∈BoxTuple M):m.Monic∧m.natDegree < M∧a∈coprimeLt m∧b∈H M:=by
 simp only[BoxTuple,mem_biUnion,Bs] at h
 rcases h with ⟨m',hm',a',ha',b',hb',e⟩
 rcases Ex e with ⟨rfl,h2⟩;rcases Ex h2 with ⟨rfl,rfl⟩
 exact ⟨((Gu _ _).mp hm').1,((Gu _ _).mp hm').2,ha',hb'⟩
lemma Jh {n M:ℕ} {t:E×E×E}
 (ht:t∈BoxTuple M) (hn:M ≤ n):boxPoly n t∈H n:=by
 rcases t with ⟨m,a,b⟩;obtain ⟨hm,hd,ha,hb⟩:=Jg ht
 unfold boxPoly;dsimp only;refine Gl ?_ (Gm hn hb)
 rw[Y];by_cases e:a=0;· left;simp[e]
 by_cases h:(a*X^n)/ₘm=0;· left;exact h
 right;have a2:a.natDegree < m.natDegree:=((Y _ a).mp ((Gv m a).mp ha).1).resolve_left e;have a0:=B8 hm.ne_zero h
 have a1:(m*((a*X^n)/ₘm)).natDegree=(a*X^n).natDegree:=by
  conv_rhs=>rw[←B9 (a*X^n) m,E4]
  symm;refine El ?_
  rcases Gf (p:=a*X^n) hm with h0|hl
  · rw[h0,Ek,a0];omega
  · rw[a0];omega
 rw[B8 e (Bj n Bn),B6] at a1;omega
lemma Jj {M n:ℕ} (hM:1 ≤ M) (hn:4*M+2 ≤ n):Set.InjOn (boxTheta n) (BoxTuple M:Set _):=by
 intro t₁ ht₁ t₂ ht₂ heq
 have hp:boxPoly n t₁=boxPoly n t₂:=by
  have h1:=Jh (n:=n) (M:=M) ht₁ (by omega);have h2:=Jh (n:=n) (M:=M) ht₂ (by omega)
  ext j;by_cases hj:j < n
  · have hf:=E5 heq ⟨n-1 - j,by omega⟩;unfold boxTheta thetaOfPoly at hf;dsimp only at hf;rwa[show n-1 - (n-1 - j)=j by omega] at hf
  · rw[(Gh n _).mp h1 j (by omega),(Gh n _).mp h2 j (by omega)]
 rcases t₁ with ⟨m₁,a₁,b₁⟩;rcases t₂ with ⟨m₂,a₂,b₂⟩
 obtain ⟨hm₁,hd₁,ha₁,hb₁⟩:=Jg ht₁;obtain ⟨hm₂,hd₂,ha₂,hb₂⟩:=Jg ht₂;unfold boxPoly at hp;dsimp only at hp;set Q₁:=(a₁*X^n)/ₘm₁;set R₁:=(a₁*X^n) %ₘ m₁;set Q₂:=(a₂*X^n)/ₘm₂;set R₂:=(a₂*X^n) %ₘ m₂
 have hq:Q₁+Q₂=b₁+b₂:=by
  have:=Bp (·+(Q₂+b₁)) hp
  simpa[show (Q₁+b₁)+(Q₂+b₁)=(Q₁+Q₂)+(b₁+b₁) by ring,show (Q₂+b₂)+(Q₂+b₁)=(Q₂+Q₂)+(b₁+b₂) by ring,G3] using this
 have a2:(a₁*m₂+a₂*m₁)*X^n=(b₁+b₂)*(m₁*m₂)+(R₁*m₂+R₂*m₁):=by
  have d1:Q₁*m₁+R₁=a₁*X^n:=by rw[Bb,E4];exact B9 _ m₁
  have d2:Q₂*m₂+R₂=a₂*X^n:=by rw[Bb,E4];exact B9 _ m₂
  calc (a₁*m₂+a₂*m₁)*X^n=(a₁*X^n)*m₂+(a₂*X^n)*m₁:=by ring
   _=(Q₁*m₁+R₁)*m₂+(Q₂*m₂+R₂)*m₁:=by rw[←d1,←d2]
   _=(Q₁+Q₂)*(m₁*m₂)+(R₁*m₂+R₂*m₁):=by ring
   _=(b₁+b₂)*(m₁*m₂)+(R₁*m₂+R₂*m₁):=by rw[hq]
 have a0:m₁∈H M:=(Y M m₁).mpr (.inr hd₁);have h:m₂∈H M:=(Y M m₂).mpr (.inr hd₂);have a1:(b₁+b₂)*(m₁*m₂)+(R₁*m₂+R₂*m₁)∈H (3*M):=Gl (Lp (Gn (Gl hb₁ hb₂) (Gn a0 h)))
  (Gl (Lp (Gn (Gm hd₁.le (Gx hm₁)) h))
   (Lp (Gn (Gm hd₂.le (Gx hm₂)) a0)))
 have e:a₁*m₂=a₂*m₁:=G7 <| by
  ext i;have:=Bp (λf:E=>f.coeff (i+n)) a2;rw[coeff_mul_X_pow,Mz a1 _] at this;exact this
 have a3:m₁=m₂:=eq_of_monic_of_associated hm₁ hm₂ (associated_of_dvd_dvd
  (((Gv m₁ a₁).mp ha₁).2.symm.dvd_of_dvd_mul_left ⟨a₂,by rw[e,Bb]⟩)
  (((Gv m₂ a₂).mp ha₂).2.symm.dvd_of_dvd_mul_left ⟨a₁,by rw[←e,Bb]⟩))
 subst a3;have a4:a₁=a₂:=mul_right_cancel₀ hm₁.ne_zero e;subst a4;exact H5 rfl (H5 rfl (Ct hp))
lemma Jk {u v:E} {a b:ℕ} (hu:u∈H (a+1)) (e:v∈H (b+1)):(u*v).coeff (a+b)=u.coeff a*v.coeff b:=by
 rw[coeff_mul,H8 (λi j=>u.coeff i*v.coeff j),Bx a]
 · simp
 · intro i hi hne;have:=Cx.mp hi
   by_cases h1:a < i
   · rw[Mz hu i,Bm]
   · rw[Pi e (a+b-i) (by omega),Bg]
 · intro h;exact absurd (Cx.mpr (Nat.lt_succ_of_le (Nat.le_add_right a b))) h
lemma Jl {n:ℕ} {m a b p:E}
 (h:m.Monic) (ha:a∈coprimeLt m) (hp:p.Monic) (a5:p.natDegree=n) (hn:1 ≤ n):pair n (boxTheta n (m,a,b)) p=resMod m (a*(p %ₘ m))+(b*p).coeff (n-1)+resMod m (a*X^n):=by
 unfold boxTheta boxPoly;rw[Jf n hn,H0,T]
 suffices hsep:(((a*X^n)/ₘm)*p).coeff (n-1)=resMod m (a*(p %ₘ m))+resMod m (a*X^n) by rw[hsep];ring
 by_cases a2:m.natDegree=0
 · have a9:m=1:=eq_one_of_monic_natDegree_zero h a2;have b0:a=0:=Bl.mp (by simpa[a9,Ce,Gr] using ((Gv m a).mp ha).1);simp[b0,resMod,a2]
 · set Q:=(a*X^n)/ₘm;set R:=(a*X^n) %ₘ m;set e:=(a*p)/ₘm;set ra:=(a*p) %ₘ m;set f:=Q*p+e*X^n
   have a0:m*f=R*p+ra*X^n:=by
    rw[show R=a*X^n+m*Q from G8 (a*X^n) m,show ra=a*p+m*e from G8 (a*p) m]
    calc m*(Q*p+e*X^n)
     =(a*X^n*p+a*p*X^n)+m*(Q*p+e*X^n):=by rw[show a*X^n*p=a*p*X^n by ring,G3,Bu]
     _=(a*X^n+m*Q)*p+(a*p+m*e)*X^n:=by ring
   have a3:R*p+ra*X^n∈H (n+m.natDegree):=Gl
    (Mp <| by
     rcases Gf (p:=a*X^n) h with h0|hl
     · exact .inl (by change (a*X^n %ₘ m)*p=0;rw[h0,Bm])
     · exact .inr (Bh Bf (by rw[a5];exact Nat.add_comm n m.natDegree▸Nat.add_lt_add_right hl n)))
    (Mp <| by
     rcases Gf (p:=a*p) h with h0|hl
     · exact .inl (by change (a*p %ₘ m)*X^n=0;rw[h0,Bm])
     · exact .inr (Bh Bf (by rw[B6];exact Nat.add_comm n m.natDegree▸Nat.add_lt_add_right hl n)))
   have a4:f∈H n:=(Y n f).mpr <| by
    by_cases a1:f=0;· exact .inl a1
    right;by_contra hg;have a6:=Bk.mpr (Cg h.ne_zero a1);rw[leadingCoeff,a0] at a6;exact a6 (Pi a3 _ (by rw[←a0,B8 h.ne_zero a1];omega))
   have hc:=Bp (λg:E=>g.coeff (n+m.natDegree-1)) a0;rw[T] at hc
   have a8:(m*f).coeff (n+m.natDegree-1)=f.coeff (n-1):=by
    rw[show n+m.natDegree-1=m.natDegree+(n-1) by omega,Jk (Pl)
     (by simpa[show n-1+1=n by omega] using a4),h.coeff_natDegree,C7]
   have b1:(R*p).coeff (n+m.natDegree-1)=R.coeff (m.natDegree-1):=by
    rw[show n+m.natDegree-1=(m.natDegree-1)+n by omega,Jk (by simpa[show m.natDegree-1+1=m.natDegree by omega] using Gx (x:=a*X^n) h)
     (Pl),show n=p.natDegree from a5.symm,Cn hp,C6]
   have a7:(ra*X^n).coeff (n+m.natDegree-1)=ra.coeff (m.natDegree-1):=by rw[J1,Ip];congr 1;omega
   rw[a8,b1,a7,show ra=(a*(p %ₘ m)) %ₘ m from (Gz h).symm,show f.coeff (n-1)=(Q*p).coeff (n-1) by
    change (Q*p+e*X^n).coeff (n-1)=_;rw[T,J1,In,B7]] at hc
   rw[hc,E4];simp[resMod,a2,R]
lemma Jm {n:ℕ} {m a b:E}
 (hm:m.Monic) (ha:a∈coprimeLt m)
 (h:∀ w∈W n,(cont w).Monic∧(cont w).natDegree=n) (hn:1 ≤ n):r n (boxTheta n (m,a,b))=
  |(F n:ℝ)⁻¹*∑ w∈W n,chi (resMod m (a*(cont w %ₘ m)))*
   chi ((b*cont w).coeff (n-1))|:=by
 unfold r S;have hS:∑ w∈W n,chi (pair n (boxTheta n (m,a,b)) (cont w))=chi (resMod m (a*X^n))*
  ∑ w∈W n,chi (resMod m (a*(cont w %ₘ m)))*chi ((b*cont w).coeff (n-1)):=by
  rw[Bw];refine Sc λw hw=>?_
  obtain ⟨a0,a1⟩:=h w hw;rw[Jl hm ha a0 a1 hn,Ga,Ga];ring
 have e:0 < F n:=Nat.mul_pos (pow_pos (by norm_num) n) (Nat.fib_pos.mpr (by omega));rw[hS,Ec,Gb,C7,div_eq_inv_mul];symm;rw[Ec,abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr e))]
lemma Jn (q:E):q∈letters1↔q.Monic∧q.natDegree=1:=by
 constructor
 · intro h;simp only[letters1,Ck,Bl] at h
   rcases h with rfl|rfl;· exact ⟨Cd,Bq⟩
   simpa[Bq] using Gd Cd (.inr (by simp:(1:E).natDegree < X.natDegree))
 · intro ⟨hm,hd⟩
   rcases Bs.mp ((Jb 1 q).mpr ⟨hm,hd⟩) with ⟨r,e,rfl⟩
   rw[Gs] at e;simp only[Ck,Bl,letters1] at e ⊢
   rcases e with rfl|rfl<;>simp
lemma Jp (q:E):q∈letters2↔q.Monic∧q.natDegree=2:=by
 constructor
 · intro h;simp only[letters2,Ck,Bl] at h;have a0:=Gd Cd (.inr (by simp:(1:E).natDegree < X.natDegree))
   rcases h with rfl|rfl|rfl|rfl
   · exact ⟨Bd 2,B6 2⟩
   · simpa[B6] using Gd (Bd 2) (.inr (by simp:(1:E).natDegree < (X^2:E).natDegree))
   · simpa[B6] using Gd (Bd 2) (.inr (by simp:(X:E).natDegree < (X^2:E).natDegree))
   · rw[Ba];simpa[B6] using Gd (Bd 2) (.inr (by rw[a0.2,Bq,B6];norm_num))
 · intro ⟨hm,hd⟩
   rcases Bs.mp ((Jb 2 q).mpr ⟨hm,hd⟩) with ⟨r,hr,rfl⟩
   have e:r=C (r.coeff 1)*X+C (r.coeff 0):=by
    ext j;match j with
    | 0|1=>simp
    | k+2=>rw[(Gh 2 r).mp hr (k+2) (by omega)];simp
   rw[e];simp only[letters2,Ck,Bl]
   rcases G1 (r.coeff 1) with h1|h1<;>rcases G1 (r.coeff 0) with h0|h0<;>simp[h1,h0,Ba]
lemma Jq:letters1.card=2:=by rw[show letters1=mD 1 by ext q;rw[Jn,Jb],Jc];norm_num
lemma Jr:letters2.card=4:=by rw[show letters2=mD 2 by ext q;rw[Jp,Jb],Jc];norm_num
lemma Js:Disjoint letters1 letters2:=Ev.mpr λq h e=>by
 have:=((Jn q).mp h).2;have:=((Jp q).mp e).2;omega
lemma Jt {q:E} (e:q.natDegree=1∨q.natDegree=2):q∈Hn∨q∈Hp:=by have hm:q.Monic:=G9 (λh=>by rw[h,Ek] at e;omega);exact e.imp (λh=>(Jn q).mpr ⟨hm,h⟩) (λh=>(Jp q).mpr ⟨hm,h⟩)
lemma Ju:∀ (n:ℕ) (w:List E),w∈W n→(aux w).1.Monic∧(aux w).1.natDegree=n∧(if n=0 then (aux w).2=0
 else (aux w).2.Monic∧((aux w).2.natDegree+1=n∨(aux w).2.natDegree+2=n))
 | 0,w,hw=>by simp only[W,Bl] at hw;subst hw;simp[aux]
 | 1,w,hw=>by
  simp only[W,consFinset,Bs,Er,Bl] at hw
  rcases hw with ⟨⟨q,l⟩,⟨hq,rfl⟩,rfl⟩
  obtain ⟨hm,hd⟩:=(Jn q).mp hq;simp[aux,hm,hd]
 | n+2,w,hw=>by
  simp only[W,Es,consFinset,Bs,Er] at hw
  rcases hw with ⟨⟨q,l⟩,⟨hq,hl⟩,rfl⟩|⟨⟨q,l⟩,⟨hq,hl⟩,rfl⟩
  · dsimp only at hq hl ⊢;obtain ⟨h,a2⟩:=(Jn q).mp hq;obtain ⟨e,a3,a0⟩:=Ju (n+1) l hl;rw[J (Nat.succ_ne_zero n)] at a0;have a1:(q*(aux l).1).Monic∧(q*(aux l).1).natDegree=n+2:=⟨h.mul e,by rw[B8 h.ne_zero e.ne_zero,a2,a3];omega⟩;have ha:=Gd a1.1 (q:=(aux l).2) (.inr (by omega));exact ⟨ha.1,by change (q*(aux l).1+(aux l).2).natDegree=_;rw[ha.2,a1.2],by change (if n+2=0 then _ else (aux l).1.Monic∧((aux l).1.natDegree+1=n+2∨(aux l).1.natDegree+2=n+2));rw[In];exact ⟨e,.inl (by omega)⟩⟩
  · dsimp only at hq hl ⊢;obtain ⟨h,a2⟩:=(Jp q).mp hq;obtain ⟨e,a3,a0⟩:=Ju n l hl;have a1:(q*(aux l).1).Monic∧(q*(aux l).1).natDegree=n+2:=⟨h.mul e,by rw[B8 h.ne_zero e.ne_zero,a2,a3];omega⟩
    have a5:(aux l).2=0∨(aux l).2.natDegree < (q*(aux l).1).natDegree:=by
     by_cases a4:n=0;· rw[I a4] at a0;exact .inl a0
     rw[J a4] at a0;exact .inr (by omega)
    have ha:=Gd a1.1 a5;exact ⟨ha.1,by change (q*(aux l).1+(aux l).2).natDegree=_;rw[ha.2,a1.2],by change (if n+2=0 then _ else (aux l).1.Monic∧((aux l).1.natDegree+1=n+2∨(aux l).1.natDegree+2=n+2));rw[In];exact ⟨e,.inr (by omega)⟩⟩
lemma Jv {n:ℕ} {w:List E} (e:w∈W n):(cont w).Monic∧(cont w).natDegree=n:=⟨(Ju n w e).1,(Ju n w e).2.1⟩
lemma Jw (n:ℕ):Disjoint (consFinset Hn (W (n+1))) (consFinset Hp (W n)):=Ev.mpr λ _ h e=>by
 simp only[consFinset,Bs,Er] at h e
 rcases h with ⟨⟨q1,_⟩,⟨a1,_⟩,rfl⟩;rcases e with ⟨⟨q2,_⟩,⟨a0,_⟩,he⟩
 exact Ev.mp Js a1 ((List.cons.inj he).1▸a0)
lemma Jx (p₁ p₂:E×List E) (h:p₁.1::p₁.2=p₂.1::p₂.2):p₁=p₂:=H5 (List.cons.inj h).1 (List.cons.inj h).2
lemma Jy:∀ n:ℕ,(W n).card=F n
 | 0=>by simp[W,F]
 | 1=>by rw[W,consFinset,H3 _ (λ _ _=>Jx _ _),card_product,Jq];simp[F]
 | n+2=>by
  rw[W,card_union_of_disjoint (Jw n),consFinset,consFinset,H3 _ (λ _ _=>Jx _ _),H3 _ (λ _ _=>Jx _ _),card_product,card_product,Jq,Jr,Jy (n+1),Jy n];unfold F;rw[show n+2+1=(n+1)+2 by omega,Nat.fib_add_two,show n+1+1=n+2 by omega,show n+2=(n+1)+1 by omega,show n+1+2=(n+1)+2 from rfl,Nat.fib_add_two (n:=n+1),show n+1+1=n+2 from rfl,Nat.fib_add_two (n:=n)];ring
lemma Jz (n:ℕ):0 < F n:=Nat.mul_pos (by positivity) (Nat.fib_pos.mpr (by omega))
lemma K1 (n:ℕ) (g:List E→ ℝ):∑ w∈W (n+2),g w=(∑ q∈Hn,∑ w∈W (n+1),g (q::w))+(∑ q∈Hp,∑ w∈W n,g (q::w)):=by rw[W,sum_union (Jw n),consFinset,consFinset,sum_image (λ _ _ _ _=>Jx _ _),sum_image (λ _ _ _ _=>Jx _ _),E7,E7]
def u0 (m:E):P3:=((1:E) %ₘ m,0)
lemma K2 {m:E} (hm:m.Monic):u0 m∈PrimSet m:=by
 simp only[PrimSet,u0,Ep,Er];exact ⟨⟨Gx hm,(Y _ 0).mpr (.inl rfl)⟩,λd h _ e=>
  isUnit_of_dvd_one (by rw[←B9 1 m];exact dvd_add h (H7 e _))⟩
lemma K3 {m q:E} (hm:m.Monic) {u:P3}
 (h:u∈PrimSet m):primStep m q u∈PrimSet m:=by
 simp only[PrimSet,Ep,Er] at h ⊢;refine ⟨⟨Gx hm,Gx hm⟩,λd a1 a0 e=>?_⟩
 have h1:d ∣ u.1:=by rw[←B9 u.1 m];exact dvd_add a0 (H7 e _)
 have hs:d ∣ q*u.1+u.2:=by rw[←B9 (q*u.1+u.2) m];exact dvd_add a1 (H7 e _)
 exact h.2 d h1 (by have:=dvd_add hs (dvd_mul_of_dvd_right h1 q);rwa[show q*u.1+u.2+q*u.1=u.2 by rw[Hh,G3,Bu]] at this) e
def K4 (m q:E) (u:P3):P3:=(u.2,(u.1+q*u.2) %ₘ m)
lemma K5 {m q:E} (hm:m.Monic) {u:P3}
 (hu:u∈PrimSet m):K4 m q u∈PrimSet m:=by
 simp only[PrimSet,K4,Ep,Er] at hu ⊢;refine ⟨⟨hu.1.2,Gx hm⟩,λd h a0 e=>?_⟩
 have hs:d ∣ u.1+q*u.2:=by rw[←B9 (u.1+q*u.2) m];exact dvd_add a0 (H7 e _)
 exact hu.2 d (by simpa[G5] using dvd_add hs (dvd_mul_of_dvd_right h q)) h e
lemma K6 {m q:E} (h:m.Monic) {u:P3}
 (e:u∈PrimSet m):primStep m q (K4 m q u)=u:=by
 simp only[PrimSet,Ep,Er] at e;simp only[primStep,K4];ext1
 · dsimp;rw[G8 (u.1+q*u.2) m,show q*u.2+(u.1+q*u.2+m*((u.1+q*u.2)/ₘm))=u.1+m*((u.1+q*u.2)/ₘm) by
   rw[←Ba,G6],Gy h,Gw h e.1.1]
 · exact Gw h e.1.2
lemma K7 {m q:E} (h:m.Monic) {u:P3}
 (e:u∈PrimSet m):K4 m q (primStep m q u)=u:=by
 simp only[PrimSet,Ep,Er] at e;simp only[primStep,K4];ext1
 · exact Gw h e.1.1
 · dsimp;rw[Gw h e.1.1,G8 (q*u.1+u.2) m,show (q*u.1+u.2+m*((q*u.1+u.2)/ₘm))+q*u.1=u.2+m*((q*u.1+u.2)/ₘm) by
   rw[Hh,E4 (q*u.1+u.2),G4],Gy h,Gw h e.1.2]
def K8 (m:E) (u:P3):P3:=((u.1+u.2) %ₘ m,u.2)
lemma K9 {m:E} (hm:m.Monic) {u:P3}
 (hu:u∈PrimSet m):K8 m u∈PrimSet m:=by
 simp only[PrimSet,K8,Ep,Er] at hu ⊢;refine ⟨⟨Gx hm,hu.1.2⟩,λd a0 h e=>?_⟩
 have hs:d ∣ u.1+u.2:=by rw[←B9 (u.1+u.2) m];exact dvd_add a0 (H7 e _)
 exact hu.2 d (by simpa[G5] using dvd_add hs h) h e
lemma Ka {m:E} (h:m.Monic) {u:P3}
 (e:u∈PrimSet m):K8 m (K8 m u)=u:=by
 simp only[PrimSet,Ep,Er] at e;simp only[K8];ext1
 · dsimp;rw[G8 (u.1+u.2) m,show u.1+u.2+m*((u.1+u.2)/ₘm)+u.2=u.1+m*((u.1+u.2)/ₘm) by
   rw[Hh,G5],Gy h,Gw h e.1.1]
 · rfl
lemma Kb {m q:E} (h:m.Monic) {u:P3}
 (e:u∈PrimSet m):primStep m (q+1) (K4 m q u)=K8 m u:=by
 have heq:=K6 h e (q:=q);have hu':=Er.mp (Ep.mp e).1;simp only[primStep,K8] at heq ⊢;ext1
 · dsimp;rw[H0,C7,show q*(K4 m q u).1+(K4 m q u).1+(K4 m q u).2=(q*(K4 m q u).1+(K4 m q u).2)+(K4 m q u).1 by ring,J0 _ _ m h,(Ex heq).1,(Ex heq).2]
 · exact (Ex heq).2
lemma Kc {m:E} (hm:m.Monic):∀ w:List E,primWalk m w (u0 m)=((aux w).1 %ₘ m,(aux w).2 %ₘ m)
 | []=>by simp[primWalk,aux,u0]
 | q::l=>by
  rw[primWalk,Kc hm l];simp only[primStep,aux];ext1
  · conv_rhs=>rw[←B9 (aux l).1 m,←B9 (aux l).2 m]
    rw[show q*((aux l).1 %ₘ m+m*((aux l).1/ₘm))+((aux l).2 %ₘ m+m*((aux l).2/ₘm))=(q*((aux l).1 %ₘ m)+(aux l).2 %ₘ m)+m*(q*((aux l).1/ₘm)+(aux l).2/ₘm) by ring,Gy hm]
  · exact Gw hm (Gx hm)
def Kd:ℝ:=(1+Real.sqrt 5) / 2
lemma Ke:0 < Kd:=by unfold Kd;positivity
lemma Kf:Kd≠0:=ne_of_gt Ke
lemma Kg:Kd^2=Kd+1:=by unfold Kd;have e:Real.sqrt 5^2=5:=Real.sq_sqrt (by norm_num);nlinarith
lemma Kh (k:ℤ):Kd^(-(k+1))+Kd^(-(k+2))=Kd^(-k):=by
 have e:=Kf
 have h1:Kd^(-(k+1))=Kd^(-(k+2))*Kd:=by rw[show-(k+1)=-(k+2)+1 by ring,zpow_add_one₀ e]
 have h:Kd^(-k)=Kd^(-(k+2))*Kd^2:=by rw[show-k=-(k+2)+2 by ring,Cs e];norm_cast
 rw[h1,h,Kg];ring
def Kj (m:ℕ):ℕ→ E→ E→ ℝ
 | s,r0,r1=>
  if r0≠0∧r1≠0∧(r1.natDegree+1=r0.natDegree∨r1.natDegree+2=r0.natDegree) then
   let s':=s+(r0.natDegree-r1.natDegree)
   if m+1 ≤ s' then Kd^(-(s':ℤ))
   else if s'=m then
    let e:=r0 %ₘ r1
    if e≠0∧e.natDegree+1=r1.natDegree then Kd^(-((m+1):ℤ))
    else Kd^(-((m+2):ℤ))
   else
    let e:=r0 %ₘ r1
    if e≠0∧(e.natDegree+1=r1.natDegree∨e.natDegree+2=r1.natDegree) then
     Kj m s' r1 e
    else 0
  else 0
termination_by s _ _=>m+1-s
decreasing_by omega
def Kk (M:ℕ) (s:P3):ℝ:=Kj M 0 s.1 s.2
def Kl (m s:ℕ) (h e:E):Prop:=0 < Kj m s h e
lemma Km (m s:ℕ) (h e:E):0 ≤ Kj m s h e:=by
 rw[Kj];dsimp only
 by_cases hc:h≠0∧e≠0∧(e.natDegree+1=h.natDegree∨e.natDegree+2=h.natDegree)
 · rw[I hc]
   by_cases h1:m+1 ≤ s+(h.natDegree-e.natDegree)
   · rw[I h1];exact le_of_lt (E1 Ke _)
   · rw[J h1]
     by_cases h2:s+(h.natDegree-e.natDegree)=m
     · rw[I h2];split_ifs<;>exact le_of_lt (E1 Ke _)
     · rw[J h2];split_ifs
       · exact Km m _ _ _
       · exact Hj
 · rw[J hc]
termination_by m+1-s
decreasing_by
 have hd:1 ≤ h.natDegree-e.natDegree:=by rcases hc.2.2 with hd|hd<;>omega
 omega
lemma Kn (m s:ℕ) (h e:E):0 < Kj m s h e↔Kl m s h e:=Iff.rfl
lemma Kp (m s:ℕ) (r0 e:E):Kl m s r0 e↔r0≠0∧e≠0∧(e.natDegree+1=r0.natDegree∨e.natDegree+2=r0.natDegree)∧(if m ≤ s+(r0.natDegree-e.natDegree) then True
 else
  let r2:=r0 %ₘ e
  r2≠0∧(r2.natDegree+1=e.natDegree∨r2.natDegree+2=e.natDegree)∧Kl m (s+(r0.natDegree-e.natDegree)) e r2):=by
 unfold Kl;rw[Kj];dsimp only
 by_cases hc:r0≠0∧e≠0∧(e.natDegree+1=r0.natDegree∨e.natDegree+2=r0.natDegree)
 · rw[I hc]
   by_cases h1:m+1 ≤ s+(r0.natDegree-e.natDegree)
   · rw[I h1,I (show m ≤ s+(r0.natDegree-e.natDegree) by omega)];exact ⟨λ _=> ⟨hc.1,hc.2.1,hc.2.2,trivial⟩,λ _=>E1 Ke _⟩
   · rw[J h1]
     by_cases h2:s+(r0.natDegree-e.natDegree)=m
     · rw[I h2,I (show m ≤ s+(r0.natDegree-e.natDegree) by omega)];exact ⟨λ _=> ⟨hc.1,hc.2.1,hc.2.2,trivial⟩,λ _=>by split_ifs<;>exact E1 Ke _⟩
     · rw[J h2,J (show ¬(m ≤ s+(r0.natDegree-e.natDegree)) by omega)]
       split_ifs with h3
       · exact ⟨λh=> ⟨hc.1,hc.2.1,hc.2.2,h3.1,h3.2,h⟩,λh=>h.2.2.2.2.2⟩
       · exact ⟨λh=>absurd h (lt_irrefl 0),λh=>absurd ⟨h.2.2.2.1,h.2.2.2.2.1⟩ h3⟩
 · rw[J hc];exact ⟨λh=>absurd h (lt_irrefl 0),λh=>absurd ⟨h.1,h.2.1,h.2.2.1⟩ hc⟩
def Kq (M:ℕ):Finset (P3):=mD (2*M+1)×ˢ(mD (2*M) ∪ mD (2*M-1))
def O (M:ℕ):Finset (P3):=(Kq M).filter λs=>Kl M 0 s.1 s.2
def N (l:E) (pq:P3):P3:=((l*pq.1+pq.2)/ₘX^l.natDegree,pq.1/ₘX^l.natDegree)
def Kt (K n:ℕ) (pq:P3):P3:=(pq.1/ₘX^(n-K),pq.2/ₘX^(n-K))
lemma Ku (pq:P3):N X pq=(pq.1+pq.2/ₘX,pq.1/ₘX):=by simp only[N,Bq,Cb];congr 1;rw[show X*pq.1+pq.2=pq.1*X^1+pq.2 by ring,show (pq.1*X^1+pq.2)/ₘX=(pq.1*X^1+pq.2)/ₘX^1 by simp,J4,J5];simp
lemma Kv (pq:P3):N (X^2) pq=(pq.1+pq.2/ₘX^2,pq.1/ₘX^2):=by simp only[N,B6];congr 1;rw[Bb (X^2),J4,J5]
lemma Kw {K n:ℕ} {l:E} {w:List E} (e:K ≤ n):Kt K (n+l.natDegree) (aux (l::w))=N l (Kt K n (aux w)):=by
 simp only[Kt,N,aux];ext1
 · rw[show n+l.natDegree-K=(n-K)+l.natDegree by omega,J4,J4,Ja,J8]
 · rw[show n+l.natDegree-K=(n-K)+l.natDegree by omega,J8]
lemma Kx {M:ℕ} (hM:1 ≤ M) {l:E}
 (hl:l∈Hn∨l∈Hp) {s:P3}
 (hs:s∈Kq M):N l s∈Kq M:=by
 simp only[Kq,Er,Es,Jb] at hs ⊢;obtain ⟨⟨a0,a1⟩,hq⟩:=hs;have e:l.Monic∧(l.natDegree=1∨l.natDegree=2):=hl.elim (λh=> ⟨((Jn l).mp h).1,.inl ((Jn l).mp h).2⟩)
  (λh=> ⟨((Jp l).mp h).1,.inr ((Jp l).mp h).2⟩)
 have a2:=Gd (e.1.mul a0) (q:=s.2) (.inr (by
  rw[B8 e.1.ne_zero a0.ne_zero,a1]
  rcases hq with ⟨_,h⟩|⟨_,h⟩<;>rcases e.2 with hd|hd<;>omega))
 have a3:(l*s.1+s.2).natDegree=2*M+1+l.natDegree:=by rw[a2.2,B8 e.1.ne_zero a0.ne_zero,a1];ring
 have h1:=J9 (k:=l.natDegree) a2.1 a3 (by omega);have h2:=J9 (k:=l.natDegree) a0 a1 (by rcases e.2 with hd|hd<;>omega);rw[N];dsimp only;exact ⟨⟨h1.1,by omega⟩,by rcases e.2 with hd|hd<;>[left;right]<;>exact ⟨h2.1,by omega⟩⟩
lemma Ky {h e:E} (h0:h.Monic) (h1:e.Monic)
   (hd:e.natDegree+1=h.natDegree):let q0:=h.coeff e.natDegree+(if 1 ≤ e.natDegree then e.coeff (e.natDegree-1) else 0)
   h/ₘe=X+C q0∧h %ₘ e=h+(X+C q0)*e:=by
 intro q0;set d:=e.natDegree;have a1:(2:G)=0:=rfl
 have a0:∀ j ≥ d,(h+(X+C q0)*e).coeff j=0:=λj hj=>by
   rw[T,H0,T,J2,B5]
   by_cases a2:j=d+1
   · subst a2;rw[Ip,show d+1-1=d by rfl,show h.coeff (d+1)=1 by rw[hd];exact Cn h0,Cn h1,B1 (by omega:e.natDegree < d+1),Bg,B7,G2]
   · by_cases a3:j=d
     · subst a3;rw[Cn h1,C6]
       by_cases a4:d=0
       · dsimp only[q0];rw[show e.natDegree=d from rfl,J (by omega),B7,Bu];exact G2 _
       · rw[Ip];change h.coeff d+(e.coeff (d-1)+(h.coeff d+if 1 ≤ d then e.coeff (d-1) else 0))=0;rw[I (by omega)];ring_nf;simp[a1]
     · rw[Ip,B1 (by omega:h.natDegree < j),B1 (by omega:e.natDegree < j),B1 (by omega:e.natDegree < j-1)];simp
 exact Be (X+C q0) (h+(X+C q0)*e) h1
   ⟨by rw[E4,Bb e,G6],Ge h1 a0⟩
lemma Kz {h e:E} (h0:h.Monic) (h1:e.Monic)
   (hd:e.natDegree+2=h.natDegree):let d:=e.natDegree
   let c1:=if 1 ≤ d then e.coeff (d-1) else 0
   let c2:=if 2 ≤ d then e.coeff (d-2) else 0
   let q1:=h.coeff (d+1)+c1
   let q0:=h.coeff d+q1*c1+c2
   let q:=X^2+C q1*X+C q0
   h/ₘe=q∧h %ₘ e=h+q*e:=by
 intro d c1 c2 q1 q0 q;have a0:(2:G)=0:=rfl
 have a2:∀ j ≥ d,(h+q*e).coeff j=0:=λj hj=>by
   rw[T];simp only[q,H0,T,C5,B5,Ej,J2]
   by_cases a3:j=d+2
   · subst a3;rw[Ip,Ip,show d+2-2=d by omega,show d+2-1=d+1 by omega,show h.coeff (d+2)=1 by rw[hd];exact Cn h0,Cn h1,B1 (by omega:e.natDegree < d+1),B1 (by omega:e.natDegree < d+2)];simp[G2]
   · by_cases a4:j=d+1
     · subst a4;rw[I (by omega:1 ≤ d+1),Sa,Cn h1,C6,B1 (by omega:e.natDegree < d+1),Bg,B7]
       by_cases a6:d=0
       · rw[J (by omega:¬(2 ≤ d+1)),Bu];dsimp only[q1,c1];rw[J (by omega),B7];exact G2 _
       · rw[I (by omega:2 ≤ d+1),show d+1-2=d-1 by omega];dsimp only[q1,c1];rw[I (by omega)];ring_nf;simp[a0]
     · by_cases a5:j=d
       · subst a5;rw[h1.coeff_natDegree,C6];dsimp only[q0,c1,c2];ring_nf;simp[a0]
       · rw[B1 (by omega:h.natDegree < j),B1 (by omega:e.natDegree < j),I (by omega:1 ≤ j),B1 (by omega:e.natDegree < j-1)]
         by_cases a1:2 ≤ j
         · rw[I a1,B1 (by omega:e.natDegree < j-2)];simp
         · rw[J a1];simp
 exact Be q (h+q*e) h1 ⟨by rw[E4,Bb e,G6],Ge h1 a2⟩
lemma N0 {r0 r0' e r1':E} {k:ℕ}
 (h0:r0.Monic) (h0':r0'.Monic) (h1:e.Monic) (h1':r1'.Monic)
 (b1:r0.natDegree=r0'.natDegree) (a2:e.natDegree=r1'.natDegree)
 (a4:e.natDegree+1=r0.natDegree∨e.natDegree+2=r0.natDegree)
 (hk:k ≤ e.natDegree) (a1:∀ j ≥ k,r0.coeff j=r0'.coeff j)
 (a0:∀ j,j+(r0.natDegree-e.natDegree) ≥ k→ e.coeff j=r1'.coeff j):∀ j ≥ k,(r0 %ₘ e).coeff j=(r0' %ₘ r1').coeff j:=by
 have a5:(if 1 ≤ e.natDegree then e.coeff (e.natDegree-1) else 0)=if 1 ≤ r1'.natDegree then r1'.coeff (r1'.natDegree-1) else 0:=by
  rw[←a2];by_cases h:1 ≤ e.natDegree
  · rw[I h,I h];exact a0 _ (by rcases a4 with _|_<;>omega)
  · rw[J h,J h]
 rcases a4 with a9|a7
 · rw[(Ky h0 h1 a9).2,(Ky h0' h1' (by omega)).2];intro j hj
   have hq:r0.coeff e.natDegree+(if 1 ≤ e.natDegree then e.coeff (e.natDegree-1) else 0)=r0'.coeff r1'.natDegree+(if 1 ≤ r1'.natDegree then r1'.coeff (r1'.natDegree-1) else 0):=by rw[a5,←a2,a1 e.natDegree (by omega)]
   rw[T,T,a1 j hj,hq,H0,H0,T,T,J2,J2,B5,B5,a0 j (by omega)]
   by_cases a3:1 ≤ j;· rw[I a3,I a3,a0 (j-1) (by omega)]
   rw[J a3,J a3]
 · rw[(Kz h0 h1 a7).2,(Kz h0' h1' (by omega)).2];intro j hj
   have a8:(if 2 ≤ e.natDegree then e.coeff (e.natDegree-2) else 0)=if 2 ≤ r1'.natDegree then r1'.coeff (r1'.natDegree-2) else 0:=by
    rw[←a2];by_cases h:2 ≤ e.natDegree
    · rw[I h,I h];exact a0 _ (by omega)
    · rw[J h,J h]
   have b0:r0.coeff e.natDegree=r0'.coeff r1'.natDegree:=by rw[←a2];exact a1 _ (by omega)
   have a6:r0.coeff (e.natDegree+1)=r0'.coeff (r1'.natDegree+1):=by rw[←a2];exact a1 _ (by omega)
   simp only[a5,a8,b0,a6,H0,T,C5,B5,Ej,J2];rw[a1 j hj,a0 j (by omega)]
   have ha:(if 2 ≤ j then e.coeff (j-2) else 0)=if 2 ≤ j then r1'.coeff (j-2) else 0:=by
    by_cases h:2 ≤ j
    · rw[I h,I h];exact a0 _ (by omega)
    · rw[J h,J h]
   have hb:(if 1 ≤ j then e.coeff (j-1) else 0)=if 1 ≤ j then r1'.coeff (j-1) else 0:=by
    by_cases h:1 ≤ j
    · rw[I h,I h];exact a0 _ (by omega)
    · rw[J h,J h]
   rw[ha,hb]
lemma N1 {m s:ℕ} {r0 r0' e r1':E}
   (hs:s ≤ m) (h0:r0.Monic) (h0':r0'.Monic) (h1:e.Monic) (h1':r1'.Monic)
   (b2:r0.natDegree=2*m+1-s) (hd0':r0'.natDegree=2*m+1-s)
   (a0:e.natDegree=r1'.natDegree)
   (b1:∀ j,s+(r0.natDegree-e.natDegree)+1 ≤ j→ r0.coeff j=r0'.coeff j)
   (a2:∀ j,s+1 ≤ j→ e.coeff j=r1'.coeff j):Kl m s r0 e↔Kl m s r0' r1':=by
 rw[Kp,Kp];dsimp only;simp only[h0.ne_zero,h0'.ne_zero,h1.ne_zero,h1'.ne_zero,Hf,ne_eq,not_false_eq_true,b2,hd0',a0]
 by_cases a6:r1'.natDegree+1=2*m+1-s∨r1'.natDegree+2=2*m+1-s
 · simp only[a6,Hf];set s':=s+(2*m+1-s - r1'.natDegree)
   by_cases a9:m ≤ s';· simp[a9]
   simp only[J a9];have a3:=N0 h0 h0' h1 h1' (by omega) a0 (by omega)
     (k:=s'+1) (by omega) (λj hj=>b1 j (by omega)) (λj hj=>a2 j (by omega))
   have a7:=a3 (r1'.natDegree-1) (by omega);have b3:=a3 (r1'.natDegree-2) (by omega)
   have a4:∀ a:E,(a=0∨a.natDegree < r1'.natDegree)→((a≠0∧(a.natDegree+1=r1'.natDegree∨a.natDegree+2=r1'.natDegree))↔(a.coeff (r1'.natDegree-1)=1∨a.coeff (r1'.natDegree-2)=1)):=λa ha=>
     ⟨λ ⟨a1,hg⟩=>hg.elim
       (λh=>.inl ((G1 _).resolve_left (by have:=Bk.mpr a1;rwa[leadingCoeff,show a.natDegree=r1'.natDegree-1 by omega] at this)))
       (λh=>.inr ((G1 _).resolve_left (by have:=Bk.mpr a1;rwa[leadingCoeff,show a.natDegree=r1'.natDegree-2 by omega] at this))),
      λhc=>by
       have a1:a≠0:=λhz=>by simp[hz] at hc
       have b4:=Rl ha a1;refine ⟨a1,?_⟩
       by_cases a5:a.coeff (r1'.natDegree-1)=1
       · left;have:=C4 (by rw[a5];exact Ey:a.coeff _≠0);omega
       · right;have:=C4 (by rw[Rl hc a5];exact Ey:a.coeff _≠0)
         have b5:a.natDegree ≤ r1'.natDegree-2:=by
           by_contra hgt;exact Bk.mpr a1 (by
             rw[leadingCoeff,show a.natDegree=r1'.natDegree-1 by omega];exact (G1 _).resolve_right a5)
         omega⟩
   have a8:(r0 %ₘ e≠0∧((r0 %ₘ e).natDegree+1=e.natDegree∨(r0 %ₘ e).natDegree+2=e.natDegree))↔(r0' %ₘ r1'≠0∧((r0' %ₘ r1').natDegree+1=r1'.natDegree∨(r0' %ₘ r1').natDegree+2=r1'.natDegree)):=by rw[a0,a4 _ (by rw[←a0];exact Gf h1),a4 _ (Gf h1'),a7,b3]
   have b0:∀ (hn:r0 %ₘ e≠0) (hn':r0' %ₘ r1'≠0),((r0 %ₘ e).natDegree+1=e.natDegree∨(r0 %ₘ e).natDegree+2=e.natDegree)→((r0' %ₘ r1').natDegree+1=r1'.natDegree∨(r0' %ₘ r1').natDegree+2=r1'.natDegree)→(r0 %ₘ e).natDegree=(r0' %ₘ r1').natDegree:=λhn hn' hg hg'=>by
     rcases hg with a|a<;>rcases hg' with b|b
     · omega
     · exfalso;have hl:(r0 %ₘ e).coeff (r1'.natDegree-1)=1:=by
         rw[show r1'.natDegree-1=(r0 %ₘ e).natDegree by omega];exact Cn (G9 hn)
       rw[a7,Cz] at hl;exact H4 hl
     · exfalso;have hr:(r0' %ₘ r1').coeff (r1'.natDegree-1)=1:=by
         rw[show r1'.natDegree-1=(r0' %ₘ r1').natDegree by omega];exact Cn (G9 hn')
       rw[←a7,Cz] at hr;exact H4 hr
     · omega
   exact ⟨λ ⟨hn,hg,hr⟩=>let ⟨hn',hg'⟩:=a8.mp ⟨hn,by rwa[a0]⟩;⟨hn',hg',(N1 (m:=m) (s:=s') (by omega) h1 h1' (G9 hn) (G9 hn')
         (by omega) (by omega) (b0 hn hn' (by rwa[a0]) hg') (λj hj=>a2 j (by omega)) a3).mp hr⟩,
     λ ⟨hn',hg',hr⟩=>let ⟨hn,hg⟩:=a8.mpr ⟨hn',hg'⟩;⟨hn,by rwa[←a0],(N1 (m:=m) (s:=s') (by omega) h1 h1' (G9 hn) (G9 hn')
         (by omega) (by omega) (b0 hn hn' hg hg') (λj hj=>a2 j (by omega)) a3).mpr hr⟩⟩
 · simp[a6]
termination_by m+1-s
decreasing_by all_goals (rcases a6 with hda'|hda'<;>omega)
lemma N2 (M:ℕ) (hM:1 ≤ M):∀ (s k:ℕ) (l:List E) (r0 e:E),s ≤ M→ 2*M+1-s ≤ k→ l∈W k→ r0.Monic→ e.Monic→ r0.natDegree=2*M+1-s→ e.natDegree=(aux l).2.natDegree-(k-(2*M+1-s))→(∀ j ≥ s+1,r0.coeff j=((aux l).1/ₘX^(k-(2*M+1-s))).coeff j)→(∀ j ≥ s+1,e.coeff j=((aux l).2/ₘX^(k-(2*M+1-s))).coeff j)→ Kl M s r0 e
 | s,k,l,r0,e,hs,hle,hl,hr0m,hr1m,hr0d,hr1d,heq0,heq1=>by
   set sh:=k-(2*M+1-s)
   have b0:∃ q l',l=q::l'∧q.Monic∧(q.natDegree=1∨q.natDegree=2)∧l'∈W (k-q.natDegree):=by
     match k with
     | 0=>omega
     | 1=>
       simp only[W,consFinset,Bs,Er,Bl] at hl
       rcases hl with ⟨⟨q,_⟩,⟨hq,rfl⟩,rfl⟩;obtain ⟨hm,hd⟩:=(Jn q).mp hq
       exact ⟨q,[],rfl,hm,.inl hd,by simp[hd,W]⟩
     | k'+2=>
       simp only[W,Es,consFinset,Bs,Er] at hl
       rcases hl with ⟨⟨q,l'⟩,⟨hq,hl'⟩,rfl⟩|⟨⟨q,l'⟩,⟨hq,hl'⟩,rfl⟩
       · obtain ⟨hm,hd⟩:=(Jn q).mp hq;exact ⟨q,l',rfl,hm,.inl hd,by simpa[hd] using hl'⟩
       · obtain ⟨hm,hd⟩:=(Jp q).mp hq;exact ⟨q,l',rfl,hm,.inr hd,by simpa[hd] using hl'⟩
   obtain ⟨q,l',rfl,b4,b3,hl'⟩:=b0;have hspec':=Ju (k-q.natDegree) l' hl'
   have hr1d':e.natDegree=2*M+1-(s+q.natDegree):=by change e.natDegree=(aux l').1.natDegree-sh at hr1d;rw[hspec'.2.1] at hr1d;omega
   rw[Kp];dsimp only;refine ⟨hr0m.ne_zero,hr1m.ne_zero,by rcases b3 with h|h<;>[left;right]<;>omega,?_⟩;rw[show r0.natDegree-e.natDegree=q.natDegree by omega]
   by_cases b1:M ≤ s+q.natDegree;· simp[b1]
   rw[J b1];have a5:=hspec'.2.2;rw[In] at a5
   have a3:k-q.natDegree-(2*M+1-(s+q.natDegree))=sh:=by omega
   set a2:=(aux l').2/ₘX^sh;have a4:a2.Monic∧a2.natDegree=(aux l').2.natDegree-sh:=J9 (k:=sh) a5.1 rfl (by omega)
   have a0:a2.natDegree+1=e.natDegree∨a2.natDegree+2=e.natDegree:=by
     rcases a5.2 with h|h<;>[left;right]<;>omega
   have a6:∀ j,s+q.natDegree+1 ≤ j→ (r0+q*e).coeff j=a2.coeff j:=λj hj=>by
     rw[T,heq0 j (by omega),J3];change (q*(aux l').1+(aux l').2).coeff (j+sh)+(q*e).coeff j=((aux l').2/ₘX^sh).coeff j;rw[J3,T,show (q*e).coeff j=(q*e).coeff ((j+1)-1) by simp,Jd ((Y (q.natDegree+1) q).mpr (.inr (by omega))) (by omega),show (q*(aux l').1).coeff (j+sh)=(q*(aux l').1).coeff ((j+sh+1)-1) by simp,Jd ((Y (q.natDegree+1) q).mpr (.inr (by omega))) (by omega)]
     have b2:∑ i∈range (q.natDegree+1),q.coeff i*e.coeff (j+1-1 - i)=∑ i∈range (q.natDegree+1),q.coeff i*(aux l').1.coeff (j+sh+1-1 - i):=Sc λi hi=>by
         have:=Cx.mp hi;rw[show j+1-1 - i=j-i by omega,heq1 (j-i) (by omega)];change q.coeff i*((aux l').1/ₘX^sh).coeff (j-i)=_;rw[J3];congr 2;omega
     rw[b2];ring_nf;simp[show (2:G)=0 from rfl]
   have a7:r0 %ₘ e=r0+q*e:=(Be q (r0+q*e) hr1m
     ⟨by rw[E4,Bb e,G6],Ge hr1m λj hj=>by
       rw[a6 j (by omega)];exact B1 (by rcases a0 with h|h<;>omega)⟩).2
   have a1:∀ j,s+q.natDegree+1 ≤ j→ (r0 %ₘ e).coeff j=a2.coeff j:=by rw[a7];exact a6
   have a9:(r0 %ₘ e).natDegree=a2.natDegree:=Bc
     (Ea.mpr λj hj=>by rw[a1 j (by rcases a0 with h|h<;>omega)];exact B1 hj)
     (by rw[a1 a2.natDegree (by rcases a0 with h|h<;>omega),Cn a4.1];exact Ey)
   have a8:(r0 %ₘ e).Monic:=by rw[Monic,leadingCoeff,a9,a1 a2.natDegree (by rcases a0 with h|h<;>omega),Cn a4.1]
   exact ⟨a8.ne_zero,by rcases a0 with h|h<;>[left;right]<;>omega,N2 M hM (s+q.natDegree) (k-q.natDegree) l' e (r0 %ₘ e) (by omega) (by omega) hl' hr1m a8
       hr1d' (by rw[a3,←a4.2];exact a9) (λj hj=>by rw[a3];exact heq1 j (by omega))
       (λj hj=>by rw[a3];exact a1 j (by omega))⟩
termination_by s _ _ _ _ _=>M+1-s
decreasing_by omega
lemma N3 {M n:ℕ} (hM:1 ≤ M) (hn:2*M+1 ≤ n)
   {w:List E} (hw:w∈W n):Kt (2*M+1) n (aux w)∈O M:=by
 simp only[O,Ep];have a0:=Ju n w hw;have e:=a0.2.2;rw[In] at e;have a2:=J9 (k:=n-(2*M+1)) a0.1 a0.2.1 (by omega);have a1:=J9 (k:=n-(2*M+1)) e.1 rfl (by rcases e.2 with h|h<;>omega);exact ⟨by simp only[Kq,Kt,Er,Es,Jb];exact ⟨⟨a2.1,by omega⟩,by rcases e.2 with h|h<;>[left;right]<;>exact ⟨a1.1,by omega⟩⟩,
        N2 M hM 0 n w _ _ (Nat.zero_le M) (by omega) hw a2.1 a1.1
          (by simp only[Kt];omega) (by simp only[Kt];omega)
          (λ _ _=>by simp[Kt]) (λ _ _=>by simp[Kt])⟩
abbrev pw (k:ℕ):ℝ:=Kd^(-(k:ℤ))
abbrev N4:=@Jb
lemma Md {d:ℕ} {p:E} (h:p∈mD d):p.Monic∧p.natDegree=d:=(N4 d p).mp h
lemma Mm {d:ℕ} {p:E} (h:p.Monic∧p.natDegree=d):p∈mD d:=(N4 d p).mpr h
abbrev N5:=@Jc
lemma N6 {p q:E} {d:ℕ} (hp:p.Monic) (e:p.natDegree=d) (h:q∈H d):(p+q).Monic∧(p+q).natDegree=d:=by simpa[e] using Gd hp (e.symm▸(Y d q).mp h)
lemma N7 (k:ℕ) (g:E→ ℝ):∑ p∈H k,g p=∑ f:Fin k→ G,g (polyOfTheta k f):=sum_image λ _ _ _ _ h=>Gp k h
lemma N8:(univ:Finset (G))={0,1}:=by ext x;simp only[Hm,Ck,Bl,true_iff];exact G1 x
lemma N9 (g:E→ ℝ):∑ p∈H 1,g p=g 0+g 1:=by rw[Gs,sum_pair H4]
lemma Na (g:E→ ℝ):∑ p∈H 1,g p=∑ a:G,g (C a):=by rw[N9,N8,sum_pair H4];simp
lemma Nb (g:E→ ℝ):∑ p∈H 2,g p=∑ a:G,∑ b:G,g (C a*X+C b):=by
 rw[N7,←Hd];let e:(Fin 2→ G) ≃ G×G:=⟨λf=>(f 0,f 1),λt i=>if i=0 then t.1 else t.2,λf=>by ext i;fin_cases i<;>rfl,λ ⟨_,_⟩=>rfl⟩
 refine Fintype.sum_equiv e _ _ λf=>?_
 congr 1;unfold polyOfTheta;rw[Fin.sum_univ_two];simp[e]
lemma Nc (g:E→ ℝ):∑ p∈H 3,g p=∑ a:G,∑ b:G,∑ c:G,g (C a*X^2+C b*X+C c):=by
 rw[N7];let e:(Fin 3→ G) ≃ G×G×G:=⟨λf=>(f 0,f 1,f 2),λt i=>if i=0 then t.1 else if i=1 then t.2.1 else t.2.2,λf=>by ext i;fin_cases i<;>rfl,λ ⟨_,_,_⟩=>rfl⟩
 have h:(∑ a:G,∑ b:G,∑ c:G,g (C a*X^2+C b*X+C c))=∑ p:G×G×G,g (C p.1*X^2+C p.2.1*X+C p.2.2):=by
  calc _=∑ a,∑ bc:G×G,g (C a*X^2+C bc.1*X+C bc.2):=Sc λ _ _=>(Hd _).symm
   _=_:=(Hd _).symm
 rw[h];refine Fintype.sum_equiv e _ _ λf=>?_
 congr 1;unfold polyOfTheta;rw[Fin.sum_univ_three];simp[e,Ba]
lemma Nd (v:ℝ):∑ _:G,v=2*v:=by rw[Bz,card_univ,ZMod.card,C0];norm_num
lemma Nf (a:G) (v:ℝ):∑ x:G,(if x+a=1 then v else 0)=v:=by rw[Gc (λy=>if y=1 then v else 0) a];simp
lemma Ng (a:G) (v w:ℝ):∑ x:G,(if x+a=1 then v else w)=v+w:=by rw[Gc (λy=>if y=1 then v else w) a];simp[E4]
lemma Nh (x:G):C x∈H 1:=(Y 1 _).mpr (by by_cases h:x=0<;>[exact .inl (by simp[h]);exact .inr (by simp)])
lemma Nj {k:ℕ} (x:G) {p:E} (e:p∈H k):C x*p∈H k:=(Gh k _).mpr λj h=>by rw[B5,(Gh k p).mp e j h,Bg]
lemma Nk (a b:G):C a*X+C b∈H 2:=Gl (Nj a ((Y 2 X).mpr (.inr (by simp)))) (Lp (Nh b))
lemma Nl (m:ℕ) (hm:1 ≤ m) (a:G) (b:G→ G) (g:G→ G→ G):∑ e:G,∑ c1:G,∑ c0:G,(if e+a=1 then
 if c0+g e c1=1 then pw (m+1) else pw (m+2)
 else if c1+b e=1 then pw (m+1) else 0)=2*pw (m-1):=by
 have a0:∀ e:G,∑ c1:G,∑ c0:G,(if e+a=1 then
  if c0+g e c1=1 then pw (m+1) else pw (m+2)
  else if c1+b e=1 then pw (m+1) else 0)=if e+a=1 then 2*pw m else 2*pw (m+1):=λe=>by
  by_cases h:e+a=1
  · simp only[I h]
    calc _=∑ _:G,(pw (m+1)+pw (m+2)):=Sc λ _ _=>Ng _ _ _
     _=2*pw m:=by rw[Nd];dsimp only[pw];push_cast;rw[Kh (m:ℤ)]
  · simp only[J h]
    calc _=∑ c1:G,2*(if c1+b e=1 then pw (m+1) else 0):=Sc λ _ _=>Nd _
     _=2*pw (m+1):=by rw[←Bw,Nf]
 simp_rw[a0];rw[Ng];have hr:=Kh ((m-1:ℕ):ℤ);rw[show ((m-1:ℕ):ℤ)+1=(m:ℤ) by omega,show ((m-1:ℕ):ℤ)+2=((m+1:ℕ):ℤ) by omega] at hr;linarith
lemma Nm {r0 e:E} (h0:r0.Monic) (h1:e.Monic)
 (a1:e.natDegree+1=r0.natDegree∨e.natDegree+2=r0.natDegree):(r0/ₘe).Monic∧(r0/ₘe).natDegree=r0.natDegree-e.natDegree:=by
 rcases a1 with a3|a2
 · rw[(Ky h0 h1 a3).1];have h:=Gd Cd (q:=C (r0.coeff e.natDegree+if 1 ≤ e.natDegree then e.coeff (e.natDegree-1) else 0))
    (by rw[Bq];exact (Y 1 _).mp (Nh _))
   exact ⟨h.1,by rw[h.2,Bq];omega⟩
 · rw[(Kz h0 h1 a2).1,Ba];have a0:C (r0.coeff (e.natDegree+1)+if 1 ≤ e.natDegree then e.coeff (e.natDegree-1) else 0)*X+C (r0.coeff e.natDegree+(r0.coeff (e.natDegree+1)+if 1 ≤ e.natDegree then e.coeff (e.natDegree-1) else 0)*
    (if 1 ≤ e.natDegree then e.coeff (e.natDegree-1) else 0)+if 2 ≤ e.natDegree then e.coeff (e.natDegree-2) else 0)∈H 2:=Nk _ _
   have h:=N6 (Bd 2) (B6 2) a0;exact ⟨h.1,by omega⟩
lemma Nn {r r':E} {m:ℕ} (hr':r'.Monic) (hd:r'.natDegree=m+1):(r %ₘ r'≠0∧(r %ₘ r').natDegree+1=r'.natDegree)↔(r %ₘ r').coeff m=1:=by
 have a0:r %ₘ r'∈H (m+1):=hd▸Gx hr';refine ⟨λ ⟨e,hdg⟩=>by have:=Cn (G9 e);rwa[show (r %ₘ r').natDegree=m by omega] at this,λh=>by
  have e:r %ₘ r'≠0:=λhz=>by simp[hz] at h
  have hl:=((Y (m+1) _).mp a0).resolve_left e;have hg:=C4 (by rw[h];exact Ey:(r %ₘ r').coeff m≠0);exact ⟨e,by omega⟩⟩
lemma Np {m s:ℕ} {e h:E} (h0:e.Monic) (h1:h.Monic)
 (hd:h.natDegree+1=e.natDegree∨h.natDegree+2=e.natDegree)
 (a1:s+(e.natDegree-h.natDegree)=m) (a0:h.natDegree=m+1):Kj m s e h=if (e %ₘ h).coeff m=1 then pw (m+1) else pw (m+2):=by
 rw[Kj];dsimp only;rw[I ⟨h0.ne_zero,h1.ne_zero,hd⟩,In,I a1,Hg (Nn h1 a0) rfl rfl];rfl
 def Sol (m s:ℕ) (e A Cc:E):Finset (P3):=(mD (2*m+1-s)×ˢH (2*m+1-s)).filter λpq=>A*pq.1+Cc*pq.2=e
lemma Nq {m s:ℕ} {r0 A Cc:E}
  (hs:s ≤ m) (b6:r0∈mD (2*m+1)) (hA:A∈mD s) (hC:Cc∈H s)
  (b5:IsCoprime A Cc) (g:P3→ ℝ):∃ p0 q0:E,(p0,q0)∈Sol m s r0 A Cc∧∑ pq∈Sol m s r0 A Cc,g pq=∑ t∈H (2*m+1-2*s),g (p0+Cc*t,q0+A*t):=by
 obtain ⟨b3,b4⟩:=Md b6;obtain ⟨a1,a8⟩:=Md hA;obtain ⟨U,V,b2⟩:=b5;set q0:=(V*r0) %ₘ A;set p0:=U*r0+Cc*((V*r0)/ₘA);have a5:q0∈H s:=a8▸Gx a1
 have a0:A*p0+Cc*q0=r0:=by
  calc A*(U*r0+Cc*((V*r0)/ₘA))+Cc*q0
      =(U*A)*r0+Cc*(q0+A*((V*r0)/ₘA)):=by ring
   _=(U*A+V*Cc)*r0:=by rw[B9];ring
   _=r0:=by rw[b2,C7]
 have a3:A*p0=r0+Cc*q0:=by rw[←a0,G5]
 have a7:=N6 b3 b4 (Lp (Gn hC a5))
 have b0:p0≠0:=λh=>by rw[h,Bg] at a3;exact a7.1.ne_zero a3.symm
 have a4:p0.natDegree=2*m+1-s:=by have:=Bp natDegree a3;rw[B8 a1.ne_zero b0,a8,a7.2] at this;omega
 have a6:p0.Monic:=by have:=Bp leadingCoeff a3;rw[leadingCoeff_mul,a1.leadingCoeff,C7,a7.1.leadingCoeff] at this;exact this
 refine ⟨p0,q0,by simp only[Sol,Ep,Er,N4];exact ⟨⟨⟨a6,a4⟩,Lp a5⟩,a0⟩,?_⟩
 symm;refine sum_nbij (λt=>(p0+Cc*t,q0+A*t))
  (λt ht=>by
   simp only[Sol,Ep,Er,N4]
   have c0:Cc*t∈H (2*m+1-s):=by simpa[show s+(2*m+1-2*s)=2*m+1-s by omega] using Gn hC ht
   have c1:A*t∈H (2*m+1-s):=Mp <| by
    by_cases a2:t=0;· exact .inl (by simp[a2])
    exact .inr (Bh Bf (by have:=((Y _ t).mp ht).resolve_left a2;omega))
   refine ⟨⟨by simpa[a4] using Gd a6 (by rw[a4];exact Pd c0),Gl (Lp a5) c1⟩,?_⟩
   calc A*(p0+Cc*t)+Cc*(q0+A*t)=(A*p0+Cc*q0)+(A*Cc*t+A*Cc*t):=by ring
    _=r0:=by rw[G3,B7,a0])
  (λ _ _ _ _ e=>mul_left_cancel₀ a1.ne_zero (Ct (Ex e).2))
  (λ ⟨p,q⟩ hpq=>by
   simp only[E8,Sol,Ep,Er,N4] at hpq
   have a9:A*(p+p0)=Cc*(q+q0):=G7 <| by
    calc A*(p+p0)+Cc*(q+q0)=(A*p+Cc*q)+(A*p0+Cc*q0):=by ring
     _=r0+r0:=by rw[hpq.2,a0]
     _=0:=G3 r0
   have b9:IsCoprime A Cc:=⟨U,V,b2⟩;obtain ⟨t,ht⟩:=b9.dvd_of_dvd_mul_left ⟨p+p0,by rw[a9,Bb]⟩;have b8:p+p0=Cc*t:=mul_left_cancel₀ a1.ne_zero (by rw[a9,ht];ring)
   have b1:t∈H (2*m+1-2*s):=(Y _ t).mpr <| by
    by_cases a2:t=0;· exact .inl a2
    have b7:=(Pd (Gl hpq.1.2 (Lp a5))).resolve_left (by rw[ht];exact Cg a1.ne_zero a2);rw[ht,B8 a1.ne_zero a2,a8] at b7;exact .inr (by omega)
   exact ⟨t,b1,H5 (by dsimp;rw[←b8,G6]) (by dsimp;rw[←ht,G6])⟩)
  (λ _ _=>rfl)
lemma Nr {m s da:ℕ} {r0 A Cc:E}
  (c1:1 ≤ da) (hs:s+da ≤ m) (g:P3→ ℝ):∑ pq∈(Sol m s r0 A Cc).filter (λpq=>pq.2∈mD (2*m+1-s - da)),g pq=∑ q∈mD da,∑ pq'∈Sol m (s+da) r0 (A*q+Cc) A,g (q*pq'.1+pq'.2,pq'.1):=by
 rw[←sum_sigma (s:=mD da) (t:=λq=>Sol m (s+da) r0 (A*q+Cc) A) (f:=λx=>g (x.1*x.2.1+x.2.2,x.2.1))];symm;refine sum_nbij (λx=>(x.1*x.2.1+x.2.2,x.2.1))
  (λ ⟨q,⟨r',r2⟩⟩ hx=>by
   simp only[mem_sigma,Sol,Ep,Er,N4] at hx ⊢;obtain ⟨⟨b0,b9⟩,⟨⟨⟨e,a1⟩,b8⟩,heq⟩⟩:=hx;have a9:(q*r').Monic∧(q*r').natDegree=2*m+1-s:=⟨b0.mul e,by rw[B8 b0.ne_zero e.ne_zero,b9,a1];omega⟩;have a7:=N6 a9.1 a9.2 (Gm (l:=2*m+1-s) (by omega) b8);refine ⟨⟨⟨⟨a7.1,a7.2⟩,Pl⟩,by calc A*(q*r'+r2)+Cc*r'=(A*q+Cc)*r'+A*r2:=by ring
         _=r0:=heq⟩,e,by omega⟩)
  (λ ⟨q1,⟨r1',r12⟩⟩ h1 ⟨q2,⟨r2',r22⟩⟩ h2 he=>by
   simp only[E8,mem_sigma,Sol,Ep,Er,N4] at h1 h2;have hr:r1'=r2':=(Ex he).2;subst hr;obtain ⟨_,⟨⟨⟨a3,a6⟩,b5⟩,_⟩⟩:=h1;obtain ⟨_,⟨⟨_,b4⟩,_⟩⟩:=h2;have b3:=Be q1 r12 a3 ⟨by rw[E4,Bb],Gk a3 (by rw[a6];exact b5)⟩;have b2:=Be q2 r22 a3 ⟨by rw[E4,Bb,←(Ex he).1],Gk a3 (by rw[a6];exact b4)⟩;exact Sigma.ext (b3.1.symm.trans b2.1) (heq_of_eq (H5 rfl (b3.2.symm.trans b2.2))))
  (λ ⟨r,r'⟩ hrr=>by
   simp only[E8,Sol,Ep,Er,N4] at hrr;obtain ⟨⟨⟨⟨a8,a5⟩,_⟩,heq⟩,⟨e,a1⟩⟩:=hrr;set q:=r/ₘr';set r2:=r %ₘ r'
   have a0:q*r'+r2=r:=by rw[Bb,E4];exact B9 r r'
   have a2:q≠0:=λhz=>by
    rw[hz,Bm,Bu] at a0
    rcases Gf (p:=r) e with h0|hl
    · exact a8.ne_zero (a0.symm.trans h0)
    · rw[show r %ₘ r'=r2 from rfl,a0,a5,a1] at hl;omega
   have a4:r2.natDegree < (q*r').natDegree:=by
    rcases Gf (p:=r) e with h0|hl
    · rw[show r2=0 from h0,Ek,B8 a2 e.ne_zero,a1];omega
    · by_contra hge;have c0:=natDegree_add_le (q*r') r2;rw[a0,a5] at c0;rw[show r %ₘ r'=r2 from rfl] at hl;omega
   have b7:q.natDegree=da:=by
    have h:=El a4;rw[a0,a5,B8 a2 e.ne_zero,a1] at h;omega
   have b6:q.Monic:=by
    have b1:=leadingCoeff_add_of_degree_lt (p:=r2) (q:=q*r') (by
     by_cases h0:r2=0
     · rw[h0,degree_zero,Bt (Cg a2 e.ne_zero)];exact Em _
     · rw[Bt h0,Bt (Cg a2 e.ne_zero)];exact En.mpr a4)
    rw[E4 r2,a0,a8.leadingCoeff,leadingCoeff_mul,e.leadingCoeff,C6] at b1;exact b1.symm
   exact ⟨⟨q,(r',r2)⟩,by
    simp only[E8,mem_sigma,Sol,Ep,Er,N4];exact ⟨⟨b6,b7⟩,⟨⟨⟨e,by omega⟩,by simpa[a1,show 2*m+1-(s+da)=2*m+1-s - da by omega] using Gx (x:=r) e⟩,by calc (A*q+Cc)*r'+A*r2=A*(q*r'+r2)+Cc*r':=by ring
         _=r0:=by rw[a0,heq]⟩⟩,H5 a0 rfl⟩)
  (λ _ _=>rfl)
def Ns (m s:ℕ) (r r':E):ℝ:=if s=m then
 if r'.coeff m=1 then pw (m+1) else pw (m+2)
 else Kj m s r r'
lemma Nt {m s:ℕ} {r r':E} (hs:s < m) (hr:r.Monic) (a2:r.natDegree=2*m+1-s)
 (hr':r'.Monic) {e:ℕ} (a0:e=1∨e=2) (a1:r'.natDegree=2*m+1-s - e)
 (hsm':s+e ≤ m):Ns m s r r'=Ns m (s+e) r' (r %ₘ r'):=by
 simp only[Ns,J (by omega:¬(s=m))];rw[Kj];dsimp only;rw[I ⟨hr.ne_zero,hr'.ne_zero,by rcases a0 with rfl|rfl<;>[left;right]<;>omega⟩,show s+(r.natDegree-r'.natDegree)=s+e by omega,In]
 by_cases heq:s+e=m
 · rw[I heq,I heq,Hg (Nn hr' (by omega:r'.natDegree=m+1)) rfl rfl];rfl
 · rw[J heq,J heq]
   by_cases h:r %ₘ r'≠0∧((r %ₘ r').natDegree+1=r'.natDegree∨(r %ₘ r').natDegree+2=r'.natDegree)
   · rw[I h]
   · rw[J h];symm;rw[Kj];dsimp only;rw[J];rintro ⟨_,h1,h2⟩;exact h ⟨h1,h2⟩
lemma Nu (m:ℕ) (r0:E) (b7:r0∈mD (2*m+1)):∀ k s:ℕ,k=m-s→ s ≤ m→∀ A Cc:E,A∈mD s→ Cc∈H s→ IsCoprime A Cc→∑ pq∈Sol m s r0 A Cc,Ns m s pq.1 pq.2=(2:ℝ)^(m-s)*pw s:=by
 intro k;induction k using Hb with
 | h k ih=>
  intro s hk hs A Cc hA hC hcop;obtain ⟨a4,c2⟩:=Md hA
  have c5:∀ {e:ℕ} {q:E},1 ≤ e→ q∈mD e→ A*q+Cc∈mD (s+e)∧A∈H (s+e)∧IsCoprime (A*q+Cc) A:=fun {e q} a0 hq=>by
   obtain ⟨b8,c6⟩:=Md hq;have c1:(A*q).Monic∧(A*q).natDegree=s+e:=⟨a4.mul b8,by rw[B8 a4.ne_zero b8.ne_zero,c2,c6]⟩;obtain ⟨U,V,d1⟩:=hcop;exact ⟨Mm (N6 c1.1 c1.2 (Lp hC)),Pl,⟨V,U+q*V,by calc V*(A*q+Cc)+(U+q*V)*A=(U*A+V*Cc)+(q*V*A+q*V*A):=by ring
      _=1:=by rw[G3,B7,d1]⟩⟩
  by_cases a8:s=m
  · subst a8
    obtain ⟨p0,q0,_,heq⟩:=Nq Hj b7 hA hC hcop λpq=>Ns s s pq.1 pq.2
    rw[heq,show 2*s+1-2*s=1 by omega,N9,Hc,pow_zero,C7];simp only[Ns,↓reduceIte,Bg,B7,C6,T,show A.coeff s=1 by rw[←c2];exact Cn a4];have hr:=Kh (s:ℤ)
    rcases G1 (q0.coeff s) with h0|h1
    · simp only[h0,Bu,↓reduceIte,H4];rw[E4];exact hr
    · simp only[h1,G2,H4,↓reduceIte];exact hr
  · have c7:s < m:=by omega
    have a2:∀ (e:ℕ) (a0:e=1∨e=2) (hsm':s+e ≤ m),∑ pq∈(Sol m s r0 A Cc).filter (λpq=>pq.2∈mD (2*m+1-s - e)),Ns m s pq.1 pq.2=(2:ℝ)^e*((2:ℝ)^(m-(s+e))*pw (s+e)):=λe a0 hsm'=>by
     have c3:∀ pq∈(Sol m s r0 A Cc).filter (λpq=>pq.2∈mD (2*m+1-s - e)),Ns m s pq.1 pq.2=Ns m (s+e) pq.2 (pq.1 %ₘ pq.2):=λ ⟨r,r'⟩ h=>by
      obtain ⟨hs',hr'⟩:=Ep.mp h;obtain ⟨a9,a1⟩:=Md (Er.mp (Ep.mp hs').1).1;obtain ⟨a5,a6⟩:=Md hr';exact Nt c7 a9 a1 a5 a0 a6 hsm'
     rw[sum_congr rfl c3,Nr (by rcases a0 with rfl|rfl<;>omega) hsm']
     calc _=∑ q∈mD e,∑ pq'∈Sol m (s+e) r0 (A*q+Cc) A,Ns m (s+e) pq'.1 pq'.2:=
           Sc λq _=>Sc λ ⟨r',r2⟩ h=>by
            simp only[Sol,Ep,Er,N4] at h;rw[show q*r'+r2=r2+r'*q by ring,Gy h.1.1.1,Gw h.1.1.1 (by rw[h.1.1.2];exact h.1.2)]
      _=∑ _∈mD e,(2:ℝ)^(m-(s+e))*pw (s+e):=
           Sc λq hq=>by
            obtain ⟨h1,h2,h3⟩:=c5 (by rcases a0 with rfl|rfl<;>omega) hq;exact ih (m-(s+e)) (by rcases a0 with rfl|rfl<;>omega) (s+e) rfl hsm' _ _ h1 h2 h3
      _=_:=by rw[Bz,N5,C0,Hk,Hl]
    have hd:Disjoint ((Sol m s r0 A Cc).filter λpq=>pq.2∈mD (2*m+1-s - 1))
      ((Sol m s r0 A Cc).filter λpq=>pq.2∈mD (2*m+1-s - 2)):=
     Ev.mpr λ _ h1 h2=>by
      have:=(Md (Ep.mp h1).2).2;have:=(Md (Ep.mp h2).2).2;omega
    have b1:∑ pq∈Sol m s r0 A Cc,Ns m s pq.1 pq.2=(∑ pq∈(Sol m s r0 A Cc).filter (λpq=>pq.2∈mD (2*m+1-s - 1)),Ns m s pq.1 pq.2)+(∑ pq∈(Sol m s r0 A Cc).filter (λpq=>pq.2∈mD (2*m+1-s - 2)),Ns m s pq.1 pq.2):=by
     rw[←sum_union hd];symm
     refine C2 (union_subset (Cy _ _) (Cy _ _)) λ ⟨r,r'⟩ hrr hn=>?_
     simp only[Es,Ep,not_or,not_and] at hn;have a1:=(Md (Er.mp (Ep.mp hrr).1).1).2;simp only[Ns,J a8];rw[Kj];dsimp only;rw[J];rintro ⟨_,hr'0,a0⟩
     rcases a0 with h1|h2
     · exact hn.1 hrr (Mm ⟨G9 hr'0,by rw[a1] at h1;omega⟩)
     · exact hn.2 hrr (Mm ⟨G9 hr'0,by rw[a1] at h2;omega⟩)
    rw[b1,a2 1 (.inl rfl) (by omega),Cb]
    by_cases d3:s+1=m
    · have b3:∑ pq∈(Sol m s r0 A Cc).filter (λpq=>pq.2∈mD (2*m+1-s - 2)),Ns m s pq.1 pq.2=2*pw (m+1):=by
       rw[sum_filter,show (∑ pq∈Sol m s r0 A Cc,if pq.2∈mD (2*m+1-s - 2) then Ns m s pq.1 pq.2 else 0)=∑ pq∈Sol m s r0 A Cc,if pq.2∈mD (2*m+1-s - 2) then pw (m+1) else 0 from
        Sc λ ⟨r,r'⟩ hrr=>by
         by_cases a3:r'∈mD (2*m+1-s - 2)
         · rw[I a3,I a3];obtain ⟨a5,a6⟩:=Md a3;obtain ⟨a9,a1⟩:=Md (Er.mp (Ep.mp hrr).1).1;simp only[Ns,J a8];rw[Kj];dsimp only
           have d4:r.natDegree=m+2:=by rw[a1];omega
           have d2:r'.natDegree=m:=by rw[a6];omega
           rw[I ⟨a9.ne_zero,a5.ne_zero,.inr (by omega)⟩,Ip,show s+(r.natDegree-r'.natDegree)=m+1 by omega]
         · rw[J a3,J a3]]
       obtain ⟨p0,q0,b5,heq⟩:=Nq hs b7 hA hC hcop λpq=>
        if pq.2∈mD (2*m+1-s - 2) then pw (m+1) else 0
       have b2:q0∈H (m+2):=by simpa[show 2*m+1-s=m+2 by omega] using (Er.mp (Ep.mp b5).1).2
       rw[heq,show 2*m+1-2*s=3 by omega,Nc]
       have c9:∀ a b c:G,q0+A*(C a*X^2+C b*X+C c)∈mD (2*m+1-s - 2)↔a+q0.coeff (m+1)=0∧b+(q0.coeff m+a*(if 1 ≤ s then A.coeff (s-1) else 0))=1:=λa b c=>by
        rw[show 2*m+1-s - 2=m by omega,N4];set f:=q0+A*(C a*X^2+C b*X+C c)
        have b4:C a*X^2+C b*X+C c∈H 3:=by rw[Ba];exact Gl (Nj a ((Y 3 (X^2)).mpr (.inr (by rw[B6];decide)))) (Gm (by omega:2 ≤ 3) (Nk b c))
        have b6:f∈H (m+2):=Gl b2 ((Y (m+2) _).mpr (by
         rcases (Y 3 _).mp b4 with hz|hl
         · exact .inl (by rw[hz,Bg])
         · exact .inr (Bh Bf (by omega))))
        have c4:A.natDegree=m-1:=by omega
        have b9:f.coeff (m+1)=q0.coeff (m+1)+a:=by change (q0+A*(C a*X^2+C b*X+C c)).coeff (m+1)=_;rw[T,H1,H1,T,T,show A*(C a*X^2)=(A*C a)*X^2 by ring,J1,Ip,show m+1-2=m-1 by omega,Bb A,B5,←c4,Cn a4,C6,show A*(C b*X)=X*(C b*A) by ring,J2,Ip,B5,B1 (by omega:A.natDegree < m+1-1),Bg,Bb A (C c),B5,B1 (by omega:A.natDegree < m+1),Bg,B7,B7]
        have c0:f.coeff m=q0.coeff m+(b+a*(if 1 ≤ s then A.coeff (s-1) else 0)):=by
         change (q0+A*(C a*X^2+C b*X+C c)).coeff m=_;rw[T,H1,H1,T,T,show A*(C a*X^2)=(A*C a)*X^2 by ring,J1,show A*(C b*X)=X*(C b*A) by ring,J2,I (by omega:1 ≤ m),show m-1=A.natDegree by omega,B5,Cn a4,C6,Bb A (C c),B5,B1 (by omega:A.natDegree < m),Bg,B7]
         by_cases a7:1 ≤ s
         · rw[I (by omega:2 ≤ m),I a7,show m-2=s-1 by omega,Bb A,B5];ring
         · rw[J (by omega:¬(2 ≤ m)),J a7];ring
        constructor
        · rintro ⟨hfm,hfd⟩;have h0:f.coeff (m+1)=0:=Cz
          have h1:f.coeff m=1:=by rw[←hfd];exact Cn hfm
          rw[b9] at h0;rw[c0] at h1;exact ⟨by rw[E4];exact h0,by rw[←h1];ring⟩
        · rintro ⟨ha,hb⟩
          have h0:f.coeff (m+1)=0:=by rw[b9,E4];exact ha
          have h1:f.coeff m=1:=by rw[c0,←hb];ring
          have b0:f.natDegree=m:=Bc
           (Ea.mpr λj hj=>by
            by_cases c8:j=m+1;· rwa[c8]
            exact (Gh (m+2) f).mp b6 j (by omega))
           (by rw[h1];exact Ey)
          exact ⟨Mo b0 h1,b0⟩
       simp_rw[c9];have a7:∀ a b:G,∑ _:G,(if a+q0.coeff (m+1)=0∧b+(q0.coeff m+a*(if 1 ≤ s then A.coeff (s-1) else 0))=1
          then pw (m+1) else 0)=
         2*(if a+q0.coeff (m+1)=0 then
          if b+(q0.coeff m+a*(if 1 ≤ s then A.coeff (s-1) else 0))=1
          then pw (m+1) else 0 else 0):=λa b=>by
        rw[Nd];congr 1;by_cases ha:a+q0.coeff (m+1)=0<;>simp[ha]
       simp_rw[a7,←Bw];have d0:∀ a:G,∑ b:G,(if a+q0.coeff (m+1)=0 then
         if b+(q0.coeff m+a*(if 1 ≤ s then A.coeff (s-1) else 0))=1
         then pw (m+1) else 0 else 0)=if a+q0.coeff (m+1)=0 then pw (m+1) else 0:=λa=>by
        by_cases ha:a+q0.coeff (m+1)=0;· simp only[I ha];exact Nf _ _
        simp[ha]
       simp_rw[d0];rw[Gc (λy=>if y=0 then pw (m+1) else 0)];simp
      rw[b3,show m-s=1 by omega,Cb,show m-(s+1)=0 by omega,pow_zero,C7];have hr:=Kh (s:ℤ);rw[show (s:ℤ)+1=((s+1:ℕ):ℤ) by omega,show (s:ℤ)+2=((m+1:ℕ):ℤ) by omega] at hr;linarith
    · rw[a2 2 (.inr rfl) (by omega),←C5,←C5,show (2:ℝ)*(2:ℝ)^(m-(s+1))=(2:ℝ)^(m-s) by
        rw[←pow_succ',show m-(s+1)+1=m-s by omega],
       show (2:ℝ)^2*(2:ℝ)^(m-(s+2))=(2:ℝ)^(m-s) by
        rw[←pow_add,show 2+(m-(s+2))=m-s by omega],←H1]
      have hr:=Kh (s:ℤ);rw[show (s:ℤ)+1=((s+1:ℕ):ℤ) by omega,show (s:ℤ)+2=((s+2:ℕ):ℤ) by omega] at hr;rw[hr]
lemma Nv {M:ℕ} (hM:1 ≤ M) {e:E} (a0:e∈mD (2*M+1)):∑ qt∈mD (2*M) ∪ mD (2*M-1),Kk M (e,qt)=(2:ℝ)^M:=by
 have h:=Nu M e a0 M 0 (by omega) (Nat.zero_le M) 1 0
  ((N4 0 1).mpr ⟨monic_one,Ce⟩) ((Y 0 0).mpr (.inl rfl)) isCoprime_one_left
 simp only[Nat.sub_zero,show ¬(0=M) by omega,Ns,pw,↓reduceIte] at h;simp only[Nat.cast_zero,neg_zero,zpow_zero,C6] at h;rw[←h]
 have a1:Sol M 0 e 1 0=({e}:Finset E)×ˢH (2*M+1):=by ext ⟨r,r'⟩;simp only[Sol,Ep,Er,Bl,C7,Bm,B7,Nat.sub_zero];exact ⟨λ ⟨⟨_,hr'⟩,he⟩=> ⟨he,hr'⟩,λ ⟨he,hr'⟩=> ⟨⟨he▸a0,hr'⟩,he⟩⟩
 rw[a1,E7,sum_singleton];refine C2 (union_subset
  (λ _ h=>Mp (.inr (by have:=(Md h).2;omega)))
  (λ _ h=>Mp (.inr (by have:=(Md h).2;omega)))) λqt _ hn=>by
  simp only[Es,not_or] at hn;unfold Kk;rw[Kj];dsimp only;rw[J];rintro ⟨_,hq0,hd⟩;have a2:=(Md a0).2
  rcases hd with h1|h2
  · exact hn.1 (Mm ⟨G9 hq0,by omega⟩)
  · exact hn.2 (Mm ⟨G9 hq0,by omega⟩)
lemma Nw {M:ℕ} (e:1 ≤ M):∑ s∈Kq M,Kk M s=(2:ℝ)^(3*M+1):=by unfold Kq;rw[E7,Sc λ _ h=>Nv e h,Bz,N5,C0,Hk,Hl,←pow_add,show 2*M+1+M=3*M+1 by omega]
def Nx (e:ℕ) (h u c:E):E:=((h*u)/ₘX^e)*X^e+c
lemma Ny (e u c:E) (a0:e∈mD 1) (h:u∈H 1):Nx 1 e u c=u*X+c:=by
 obtain ⟨a1,a2⟩:=(N4 1 e).mp a0;rw[Nx,Cb];congr 1;rw[Gs] at h;simp only[Ck,Bl] at h
 rcases h with rfl|rfl;· simp
 rw[C6,C7];ext j;rw[Bb,J2,show e/ₘX=e/ₘX^1 by simp]
 rcases j with _|_|k
 · simp
 · simp only[I (le_refl 1),Hc,J3,Bu,coeff_X_one];have:=a1.coeff_natDegree;rwa[a2] at this
 · rw[Ip,show k+2-1=k+1 by omega,J3,B1 (by omega:e.natDegree < k+1+1),Eh,In]
lemma Nz (e c:E) (a1:e∈mD 2) (h u0:G):Nx 2 e (C h*X+C u0) c=C h*X^3+C (u0+e.coeff 1*h)*X^2+c:=by
 obtain ⟨a2,a3⟩:=(N4 2 e).mp a1
 have a0:e.coeff 2=1:=by have:=Cn a2;rwa[a3] at this
 rw[Nx];congr 1;ext j;rw[J1]
 rcases j with _|_|_|_|k
 · rw[J (by omega)];simp
 · rw[In,T,B5,Cf,J (by decide:(1:ℕ)≠3),Bg,Bu,J1,J (by decide:¬(2 ≤ 1))]
 · rw[Ip,J3,H1,T,show e*(C h*X)=X*(C h*e) by ring,J2,Ip,B5,Bb e (C u0),B5,a0,T,B5,Cf,J (by decide:(2:ℕ)≠3),Bg,Bu,J1,I (le_refl 2),Hc,coeff_C_zero,show 2-2+2-1=1 by rfl];ring
 · rw[Ip,J3,H1,T,show e*(C h*X)=X*(C h*e) by ring,J2,Ip,B5,Bb e (C u0),B5,a0,B1 (by omega:e.natDegree < 3)];simp only[T,B5,Cf,J (by decide:(3:ℕ)≠2),C6,Bg,B7,Bu];simp
 · rw[Ip,J3,show k+4-2+2=k+4 by omega,H1,T,show e*(C h*X)=X*(C h*e) by ring,J2,Ip,B5,Bb e (C u0),B5,B1 (by omega:e.natDegree < k+4-1),B1 (by omega:e.natDegree < k+4)];simp
lemma Q0 {e:ℕ} {h u c:E} (a0:h∈mD e) (hu:u∈H e) (hc:c∈H e):Nx e h u c∈H (2*e):=by
 obtain ⟨_,a1⟩:=(N4 e h).mp a0;refine Gl ?_ (Lp hc);rw[Gh];intro j hj;rw[J1,Ip,J3,Sb]
 rcases (Y e u).mp hu with rfl|hl;· simp
 exact B1 (Bh Bf (by omega))
def VM (t:ℕ) (A e B D:E):Prop:=A∈mD t∧e∈H t∧B∈H t∧D∈H (if t=0 then 1 else t)∧(t=0→ A=1∧e=0∧B=0∧D=1)
lemma Q1 {t d:ℕ} {A Cc B D q:E} (hM:VM t A Cc B D) (hd:1 ≤ d) (hq:q∈mD d):VM (t+d) (A*q+Cc) A (B*q+D) B:=by
 obtain ⟨hA,hC,hB,hD,hz⟩:=hM;obtain ⟨a2,a4⟩:=(N4 t A).mp hA;obtain ⟨a0,a3⟩:=(N4 d q).mp hq;refine ⟨Mm (let a1:(A*q).Monic∧(A*q).natDegree=t+d:=⟨a2.mul a0,by rw[B8 a2.ne_zero a0.ne_zero,a4,a3]⟩;N6 a1.1 a1.2 (Lp hC)),Lp ((Y (t+1) A).mpr (.inr (by omega))),?_,by rw[In];exact Lp hB,λh=>by omega⟩
 by_cases e:t=0
 · obtain ⟨_,_,rfl,rfl⟩:=hz e;simp only[Bm,Bu];exact (Y _ 1).mpr (.inr (by rw[Ce];omega))
 · rw[J e] at hD;exact Gl ((Y (t+d) _).mpr (by
   rcases (Y t B).mp hB with rfl|hl
   · exact .inl (by simp)
   · exact .inr (Bh Bf (by omega)))) (Lp hD)
lemma Q2 {t e:ℕ} {A Cc B D q1 u c:E} (hM:VM t A Cc B D) (a2:q1∈mD e)
 (h:u∈H e) (hc:c∈H e):D*u+Cc*Nx e q1 u c∈H (t+2*e)∧B*u+A*Nx e q1 u c∈H (t+2*e):=by
 obtain ⟨hA,hC,hB,hD,hz⟩:=hM;have a1:=Q0 a2 h hc;obtain ⟨_,a3⟩:=(N4 t A).mp hA;refine ⟨Gl ?_ (Gn hC a1),Gl (Lp (Gn hB h)) ?_⟩
 · by_cases a0:t=0
   · obtain ⟨_,_,_,rfl⟩:=hz a0;simpa using Lp h
   · rw[J a0] at hD;exact Lp (Gn hD h)
 · exact Mp (by
   rcases (Y (2*e) _).mp a1 with h0|hl;· exact .inl (by rw[h0,Bg])
   exact .inr (Bh Bf (by omega)))
lemma Q3 {t:ℕ} {P:E} (hP:P∈H (t+1)) (q1:E) (e u0 c1 c0:G):let ce:=C e*X^3+C (u0+q1.coeff 1*e)*X^2+(C c1*X+C c0)
 (P*ce).coeff (t+3)=P.coeff t*e∧(P*ce).coeff (t+2)=P.coeff t*(u0+q1.coeff 1*e)+(if 1 ≤ t then P.coeff (t-1)*e else 0)∧(P*ce).coeff (t+1)=P.coeff t*c1+(if 1 ≤ t then P.coeff (t-1)*(u0+q1.coeff 1*e) else 0)+(if 2 ≤ t then P.coeff (t-2)*e else 0)∧(P*ce).coeff t=P.coeff t*c0+(if 1 ≤ t then P.coeff (t-1)*c1 else 0)+(if 2 ≤ t then P.coeff (t-2)*(u0+q1.coeff 1*e) else 0)+(if 3 ≤ t then P.coeff (t-3)*e else 0):=by
 intro ce;set v:=u0+q1.coeff 1*e;have h:∀ j ≥ t+1,P.coeff j=0:=(Gh (t+1) P).mp hP
 have ht:∀ j:ℕ,(P*ce).coeff j=(if 3 ≤ j then P.coeff (j-3)*e else 0)+(if 2 ≤ j then P.coeff (j-2)*v else 0)+(if 1 ≤ j then P.coeff (j-1)*c1 else 0)+P.coeff j*c0:=λj=>by
  have hm:∀ a:G,∀ k:ℕ,(P*(C a*X^k)).coeff j=if k ≤ j then P.coeff (j-k)*a else 0:=λa k=>by
   rw[show P*(C a*X^k)=(P*C a)*X^k by ring,J1,Bb P,B5];split_ifs<;>ring
  rw[show P*ce=P*(C e*X^3)+P*(C v*X^2)+P*(C c1*X^1)+P*(C c0*X^0) by
   dsimp[ce,v];ring,T,T,T,hm,hm,hm,hm];simp
 refine ⟨?_,?_,?_,?_⟩
 · rw[ht,I (by omega:3 ≤ t+3),I (by omega:2 ≤ t+3),I (by omega:1 ≤ t+3),show t+3-3=t by omega,show t+3-2=t+1 by omega,show t+3-1=t+2 by omega,h (t+3) (by omega),h (t+2) (by omega),h (t+1) (by omega)];simp
 · rw[ht,I (by omega:2 ≤ t+2),I (by omega:1 ≤ t+2),Sa,show t+2-1=t+1 by omega,h (t+2) (by omega),h (t+1) (by omega)]
   by_cases h1:1 ≤ t
   · rw[I (by omega:3 ≤ t+2),I h1,show t+2-3=t-1 by omega];simp[E4]
   · rw[J (by omega:¬(3 ≤ t+2)),J h1];simp[E4]
 · rw[ht,I (by omega:1 ≤ t+1),h (t+1) (by omega)]
   by_cases h2:2 ≤ t
   · rw[I (by omega:3 ≤ t+1),I (by omega:2 ≤ t+1),I (by omega:1 ≤ t),I h2,show t+1-3=t-2 by omega,show t+1-2=t-1 by omega];simp;ring
   · by_cases h1:1 ≤ t
     · rw[J (by omega:¬(3 ≤ t+1)),I (by omega:2 ≤ t+1),I h1,J h2,show t+1-2=t-1 by omega];simp[E4]
     · rw[J (by omega:¬(3 ≤ t+1)),J (by omega:¬(2 ≤ t+1)),J h1,J h2];simp
 · rw[ht];by_cases h3:3 ≤ t
   · rw[I h3,Ip,Ip];ring
   · by_cases h2:2 ≤ t
     · rw[J h3,I h2,Ip];ring
     · by_cases h1:1 ≤ t<;>[rw[J h3,J h2,I h1];rw[J h3,J h2,J h1]]<;>ring
lemma Q4 {m k:ℕ} (hm:1 ≤ m) (hk:k=1∨k=2) (b2:k ≤ m-1)
 (R0 R1:G→ G→ G→ E) (a:G) (b:G→ G) (g:G→ G→ G)
 (hd:∀ e h c0,(R0 e h c0).Monic∧(R0 e h c0).natDegree=m+2+k∧(R1 e h c0).Monic∧(R1 e h c0).natDegree=m+2)
 (ha:∀ e h c0,(R0 e h c0 %ₘ R1 e h c0).coeff (m+1)=e+a)
 (hb:∀ e h c0,(R0 e h c0 %ₘ R1 e h c0).coeff m=h+b e)
 (hg:∀ e h c0,e+a=1→ (R1 e h c0 %ₘ (R0 e h c0 %ₘ R1 e h c0)).coeff m=c0+g e h):∑ e:G,∑ h:G,∑ c0:G,Kj m (m-1 - k) (R0 e h c0) (R1 e h c0)=2*pw (m-1):=by
 have a8:∀ e h c0,Kj m (m-1 - k) (R0 e h c0) (R1 e h c0)=if e+a=1 then
  if c0+g e h=1 then pw (m+1) else pw (m+2)
  else if h+b e=1 then pw (m+1) else 0:=λe h c0=>by
  obtain ⟨b1,a7,a5,a1⟩:=hd e h c0;set R2:=R0 e h c0 %ₘ R1 e h c0;have a6:R2∈H (m+2):=a1▸Gx a5;rw[Kj];dsimp only;rw[I ⟨b1.ne_zero,a5.ne_zero,by rcases hk with rfl|rfl<;>[left;right]<;>omega⟩,In,In]
  by_cases a3:e+a=1
  · rw[I a3];have a0:R2.natDegree=m+1:=Bc
     (Ea.mpr λj hj=>(Gh (m+2) R2).mp a6 j (by omega))
     (by rw[ha,a3];exact Ey)
    have a2:R2.Monic:=Mo a0 (by rw[ha,a3]);rw[I ⟨a2.ne_zero,.inl (by rw[a0,a1])⟩,show m-1 - k+((R0 e h c0).natDegree-(R1 e h c0).natDegree)=m-1 by rw[a7,a1];omega,Np a5 a2 (.inl (by rw[a0,a1])) (by rw[a1,a0];omega) a0,hg e h c0 a3]
  · rw[J a3]
    have b0:R2.coeff (m+1)=0:=by rw[ha];exact (G1 _).resolve_right a3
    by_cases hc1':h+b e=1
    · rw[I hc1'];have a0:R2.natDegree=m:=Bc
       (Ea.mpr λj hj=>by
        by_cases a9:j=m+1;· rwa[a9]
        exact (Gh (m+2) R2).mp a6 j (by omega))
       (by rw[hb,hc1'];exact Ey)
      have a2:R2.Monic:=Mo a0 (by rw[hb,hc1']);rw[I ⟨a2.ne_zero,.inr (by rw[a0,a1])⟩,Kj];dsimp only;rw[I ⟨a5.ne_zero,a2.ne_zero,.inr (by rw[a0,a1])⟩,I (by rw[a7,a1,a0];omega),show m-1 - k+((R0 e h c0).natDegree-(R1 e h c0).natDegree)+((R1 e h c0).natDegree-R2.natDegree)=m+1 by rw[a7,a1,a0];omega]
    · rw[J hc1',J];rintro ⟨hne,hdg⟩;have a4:=Cn (G9 hne)
      rcases hdg with h1|h2
      · have heq:R2.natDegree=m+1:=by change (R0 e h c0 %ₘ R1 e h c0).natDegree=m+1;omega
        rw[heq,b0] at a4;exact H4 a4
      · have heq:R2.natDegree=m:=by change (R0 e h c0 %ₘ R1 e h c0).natDegree=m;omega
        rw[heq,hb] at a4;exact hc1' a4
 simp_rw[a8];exact Nl m hm a b g
abbrev Q5 (r D e:E) (u c:G):E:=r*X+D*C u+e*(C u*X+C c)
lemma Q6 {m:ℕ} {r0 e A h B D q1:E} (hm:1 ≤ m) (hM:VM (m-1) A h B D)
  (c6:r0∈mD (m+1)) (c5:e∈H (m+1)) (b0:q1∈mD 1):∑ u∈H 1,∑ c∈H 1,Kj m (m-1) (r0*X+D*u+h*Nx 1 q1 u c) (e*X+B*u+A*Nx 1 q1 u c)=2*(if e.coeff m=1 then pw m else pw (m+1)):=by
 obtain ⟨b1,c3⟩:=Md c6;obtain ⟨d1,d2⟩:=Md hM.1
 have b8:A.coeff (m-1)=1:=by have:=Cn d1;rwa[d2] at this
 rw[Na];simp_rw[Na,Ny q1 _ _ b0 (Nh _)]
 have hp:∀ u c:G,(Q5 r0 D h u c).Monic∧(Q5 r0 D h u c).natDegree=m+2∧(Q5 e B A u c)∈H (m+2)∧(Q5 e B A u c).coeff (m+1)=e.coeff m∧(Q5 e B A u c).coeff m=e.coeff (m-1)+u:=λu c=>by
  set R0:=Q5 r0 D h u c;set R1:=Q5 e B A u c;obtain ⟨b6,b5⟩:=Q2 hM b0 (Nh u) (Nh c);rw[Ny q1 _ _ b0 (Nh u)] at b6 b5;have b4:(r0*X).Monic∧(r0*X).natDegree=m+2:=⟨b1.mul Cd,by rw[B8 b1.ne_zero Bn,c3,Bq]⟩;have ha:=N6 b4.1 b4.2 (Lp b6);have b7:B*C u∈H m:=Lp (Gn hM.2.2.1 (Nh u))
  have b9:∀ j ≥ m,(A*C c).coeff j=0:=λj hj=>by
   rw[Bb A,B5,B1 (by omega:A.natDegree < j),Bg]
  refine ⟨by simpa[R0,Ba] using ha.1,by simpa[R0,Ba] using ha.2,
   by rw[show R1=e*X+(B*C u+A*(C u*X+C c)) by dsimp[R1,Q5];ring]
      exact Gl ((Y (m+2) _).mpr (by
      rcases (Y (m+1) e).mp c5 with hz|hl
      · exact .inl (by rw[hz,Bm])
      · exact .inr (Bh Bf (by rw[Bq];omega)))) (Lp b5),
   by dsimp[R1,Q5];rw[T,T,Bb e X,J2,I (by omega),(Gh m _).mp b7 (m+1) (by omega),H1,T,show A*(C u*X)=X*(C u*A) by ring,J2,Ip,B5,show m+1-1=m by omega,B1 (by omega:A.natDegree < m),b9 (m+1) (by omega)];simp,by dsimp[R1,Q5];rw[T,T,Bb e X,J2,I (by omega),(Gh m _).mp b7 m Hj,H1,T,show A*(C u*X)=X*(C u*A) by ring,J2,Ip,B5,b8,b9 m Hj];simp⟩
 by_cases a7:e.coeff m=1
 · rw[I a7];have c8:∀ u:G,∑ c:G,Kj m (m-1) (Q5 r0 D h u c)
       (Q5 e B A u c)=pw m:=λu=>by
    let a1:=r0*X+D*C u+h*(C u*X);let a0:=e*X+B*C u+A*(C u*X);let b3:=a1.coeff m+a0.coeff (m-1)+(a1.coeff (m+1)+a0.coeff m)*a0.coeff m
    have c4:∀ c:G,Kj m (m-1) (a1+h*C c) (a0+A*C c)=if c+b3=1 then pw (m+1) else pw (m+2):=λc=>by
     have d0:a1+h*C c=Q5 r0 D h u c:=by dsimp[a1,Q5];ring
     have c9:a0+A*C c=Q5 e B A u c:=by dsimp[a0,Q5];ring
     obtain ⟨a8,c1,a5,a3,_⟩:=hp u c;rw[←d0] at a8 c1;rw[←c9] at a5 a3;have a2:(a0+A*C c).natDegree=m+1:=Bc
      (Ea.mpr λj hj=>(Gh (m+2) _).mp a5 j (by omega)) (by rw[a3,a7];exact Ey)
     have a4:(a0+A*C c).Monic:=Mo a2 (by rw[a3,a7]);rw[Np a8 a4 (.inl (by omega)) (by omega) a2,(Ky a8 a4 (by omega)).2,a2];simp only[H0,T,J2,B5,I (by omega:1 ≤ m),I (by omega:1 ≤ m+1),Sa,show (h*C c).coeff m=0 by rw[Bb h,B5,(Gh (m-1) h).mp hM.2.1 m (by omega),Bg],show (h*C c).coeff (m+1)=0 by rw[Bb h,B5,(Gh (m-1) h).mp hM.2.1 (m+1) (by omega),Bg],show (A*C c).coeff m=0 by rw[Bb A,B5,B1 (by omega:A.natDegree < m),Bg],show (A*C c).coeff (m-1)=c by rw[Bb A,B5,b8,C6]];simp only[B7];dsimp[b3];refine Hg (by ring_nf) rfl rfl
    have b2:∀ c,Kj m (m-1) (Q5 r0 D h u c) (Q5 e B A u c)=Kj m (m-1) (a1+h*C c) (a0+A*C c):=λc=>by dsimp[a1,a0,Q5];congr 1<;>ring
    simp_rw[b2,c4];rw[Ng];exact Kh (m:ℤ)
   simp_rw[c8];exact Nd _
 · rw[J a7];have c2:e.coeff m=0:=(G1 _).resolve_right a7;have hv:∀ u c:G,Kj m (m-1) (Q5 r0 D h u c)
       (Q5 e B A u c)=if u+e.coeff (m-1)=1 then pw (m+1) else 0:=λu c=>by
    obtain ⟨a8,c1,a5,a3,c0⟩:=hp u c;rw[c2] at a3;rw[E4] at c0;set R0:=Q5 r0 D h u c;set R1:=Q5 e B A u c;have h1m':R1.coeff m=u+e.coeff (m-1):=c0
    by_cases a6:u+e.coeff (m-1)=1
    · rw[I a6];have a2:R1.natDegree=m:=Bc
       (Ea.mpr λj hj=>by
        by_cases c7:j=m+1;· rwa[c7]
        exact (Gh (m+2) R1).mp a5 j (by omega)) (by rw[h1m',a6];exact Ey)
      have a4:R1.Monic:=Mo a2 (by rw[h1m',a6]);rw[Kj];dsimp only;rw[I ⟨a8.ne_zero,a4.ne_zero,.inr (by omega)⟩,I (by omega),show m-1+(R0.natDegree-R1.natDegree)=m+1 by omega]
    · rw[J a6,Kj];dsimp only;rw[J];rintro ⟨_,hne,hdg⟩;have a9:=Cn (G9 hne)
      rcases hdg with h1|h2
      · rw[show R1.natDegree=m+1 by omega,a3] at a9;exact H4 a9
      · rw[show R1.natDegree=m by omega,h1m'] at a9;exact a6 a9
   simp_rw[hv,Nd,←Bw,Nf]
lemma Q7 {m:ℕ} {r0 r1 A Cc B D q1:E} (hm:2 ≤ m) (hM:VM (m-2) A Cc B D)
 (c1:r0∈mD (m+2)) (c0:r1∈mD m) (a0:q1∈mD 1):∑ u∈H 1,∑ c∈H 1,Kj m (m-2) (r0*X+D*u+Cc*Nx 1 q1 u c) (r1*X+B*u+A*Nx 1 q1 u c)=2*pw m:=by
 obtain ⟨a3,b8⟩:=Md c1;obtain ⟨a2,b7⟩:=Md c0;obtain ⟨c5,c6⟩:=Md hM.1
 have c4:A.coeff (m-2)=1:=by have:=Cn c5;rwa[c6] at this
 rw[Na];simp_rw[Na,Ny q1 _ _ a0 (Nh _)]
 have c2:∀ u:G,∑ c:G,Kj m (m-2) (Q5 r0 D Cc u c) (Q5 r1 B A u c)=pw m:=λu=>by
  let h:=r0*X+D*C u+Cc*(C u*X);let e:=r1*X+B*C u+A*(C u*X);let q1':=h.coeff (m+2)+e.coeff m;let q0':=h.coeff (m+1)+q1'*e.coeff m+e.coeff (m-1);let a4:=h.coeff m+e.coeff (m-2)+q1'*e.coeff (m-1)+q0'*e.coeff m
  have a1:∀ c j,m-2 ≤ j→ (Cc*C c).coeff j=0:=λc j hj=>by
   rw[Bb Cc,B5,(Gh (m-2) Cc).mp hM.2.1 j hj,Bg]
  have b1:∀ c j,m-1 ≤ j→ (A*C c).coeff j=0:=λc j hj=>by
   rw[Bb A,B5,B1 (by omega:A.natDegree < j),Bg]
  have b9:∀ c:G,Kj m (m-2) (h+Cc*C c) (e+A*C c)=if c+a4=1 then pw (m+1) else pw (m+2):=λc=>by
   obtain ⟨a6,a5⟩:=Q2 hM a0 (Nh u) (Nh c);rw[Ny q1 _ _ a0 (Nh u)] at a6 a5;have b6:(r0*X).Monic∧(r0*X).natDegree=m+3:=⟨a3.mul Cd,by rw[B8 a3.ne_zero Bn,b8,Bq]⟩;have b4:(r1*X).Monic∧(r1*X).natDegree=m+1:=⟨a2.mul Cd,by rw[B8 a2.ne_zero Bn,b7,Bq]⟩;have b0:=N6 b6.1 b6.2 (Lp a6);have a9:=N6 b4.1 b4.2 (Lp a5)
   have a8:h+Cc*C c=r0*X+(D*C u+Cc*(C u*X+C c)):=by dsimp[h,Q5];ring
   have a7:e+A*C c=r1*X+(B*C u+A*(C u*X+C c)):=by dsimp[e,Q5];ring
   have b5:(h+Cc*C c).Monic:=a8▸b0.1;have c7:(h+Cc*C c).natDegree=m+3:=a8▸b0.2;have b2:(e+A*C c).Monic:=a7▸a9.1;have b3:(e+A*C c).natDegree=m+1:=a7▸a9.2;rw[Np b5 b2 (.inr (by omega)) (by omega) b3,(Kz b5 b2 (by omega)).2,b3];simp only[H0,T,C5,B5,Ej,J2,I (by omega:2 ≤ m),I (by omega:1 ≤ m),I (by omega:1 ≤ m+1),I (by omega:2 ≤ m+1),Sa,show m+1-2=m-1 by omega,show m+1+1=m+2 by omega,a1 c m (by omega),a1 c (m+1) (by omega),a1 c (m+2) (by omega),b1 c (m-1) Hj,b1 c m (by omega),show (A*C c).coeff (m-2)=c by rw[Bb A,B5,c4,C6]];simp only[B7,Bm];refine Hg (by dsimp[a4,q1',q0'];rw[show ∀ a b:G,a=b↔a=b from λ _ _=>Iff.rfl];ring_nf) rfl rfl
  have c3:∀ c,Kj m (m-2) (Q5 r0 D Cc u c) (Q5 r1 B A u c)=Kj m (m-2) (h+Cc*C c) (e+A*C c):=λc=>by dsimp[h,e,Q5];congr 1<;>ring
  simp_rw[c3,b9];rw[Ng];exact Kh (m:ℤ)
 simp_rw[c2];exact Nd _
abbrev L1 (a b:G):E:=C a*X+C b
abbrev E2 (q1:E) (e h c1 c0:G):E:=C e*X^3+C (h+q1.coeff 1*e)*X^2+L1 c1 c0
abbrev F2 (r D Cc q1:E) (e h c1 c0:G):E:=r*X^2+D*L1 e h+Cc*E2 q1 e h c1 c0
lemma Q8 (A:E) (e h:G) (j:ℕ):(A*L1 e h).coeff j=(if 1 ≤ j then A.coeff (j-1)*e else 0)+A.coeff j*h:=by dsimp[L1];rw[H1,T,show A*(C e*X)=X*(C e*A) by ring,J2,B5,Bb A (C h),B5];split_ifs<;>ring
lemma Q9 {t:ℕ} {e A:E} (a4:e∈mD (t+2)) (hA:A∈mD t) (h c1 c0:G):let d:=e*C h+A*L1 c1 c0
 d.coeff (t+2)=h∧d.coeff (t+1)=c1+h*e.coeff (t+1)∧d.coeff t=c0+c1*(if 1 ≤ t then A.coeff (t-1) else 0)+h*e.coeff t:=by
 obtain ⟨a2,a3⟩:=Md a4;obtain ⟨a5,a6⟩:=Md hA
 have a1:e.coeff (t+2)=1:=by rw[←a3];exact Cn a2
 have a0:A.coeff t=1:=by rw[←a6];exact Cn a5
 refine ⟨?_,?_,?_⟩
 · rw[T,Bb e,B5,a1,Q8,I (by omega),B1 (by omega:A.natDegree < t+2-1),B1 (by omega:A.natDegree < t+2)];simp
 · rw[T,Bb e,B5,Q8,Ip,Sa,a0,B1 (by omega:A.natDegree < t+1)];ring
 · rw[T,Bb e,B5,Q8,a0];by_cases h1:1 ≤ t
   · rw[I h1,I h1];ring
   · rw[J h1,J h1];ring
lemma Qa {t:ℕ} {D0 e:E} (h:e∈H t) (u0 c1 c0:G) {j:ℕ} (hj:t+1 ≤ j):(D0*C u0+e*L1 c1 c0).coeff j=D0.coeff j*u0:=by rw[T,Bb D0,B5,Q8,(Gh t e).mp h (j-1) (by omega),(Gh t e).mp h j (by omega)];split_ifs<;>ring
lemma Qb {t:ℕ} {D0 Cc B0 A:E} (a3:D0∈H (t+2)) (a4:Cc∈H t) (a5:B0∈mD (t+2)) (hA:A∈mD t) (u0 e h:G):D0*C u0+Cc*L1 e h∈H (t+2)∧B0*C u0+A*L1 e h∈H (t+3):=by
 have a6:=(Md a5).2;have a7:=(Md hA).2;have hL:L1 e h∈H 2:=Nk e h
 have a0:∀ (k l:ℕ) (p q:E),p∈H k→ q∈H l→ p*q∈H (k+l):=λk l p q hp hq=>by
  by_cases a2:p=0;· rw[a2,Bm];exact Mp (.inl rfl)
  by_cases a1:q=0;· rw[a1,Bg];exact Mp (.inl rfl)
  have h1:=((Y k p).mp hp).resolve_left a2;have h2:=((Y l q).mp hq).resolve_left a1;exact Mp (.inr (Bh Bf (by omega)))
 have h1:D0*C u0∈H (t+2):=by rw[Bb];exact Nj u0 a3
 have h2:Cc*L1 e h∈H (t+2):=a0 t 2 Cc (L1 e h) a4 hL
 have h3:B0*C u0∈H (t+3):=by rw[Bb];exact Nj u0 ((Y (t+3) B0).mpr (.inr (by omega)))
 have h4:A*L1 e h∈H (t+3):=by simpa[show (t+1)+2=t+3 by omega] using a0 (t+1) 2 A (L1 e h) ((Y (t+1) A).mpr (.inr (by omega))) hL
 exact ⟨Gl h1 h2,Gl h3 h4⟩
lemma Qc {t:ℕ} {A Cc B D:E} (e:VM t A Cc B D):B+A*X^2∈mD (t+2)∧D+Cc*X^2∈H (t+2):=by
 obtain ⟨a0,a2⟩:=Md e.1;refine ⟨Mm ?_,Gl ?_ (Mp ?_)⟩
 · have a1:(A*X^2).Monic∧(A*X^2).natDegree=t+2:=⟨a0.mul (Bd 2),by rw[B8 a0.ne_zero (Bj 2 Bn),a2,B6]⟩;simpa[E4] using N6 a1.1 a1.2 (Lp e.2.2.1)
 · by_cases h:t=0
   · rw[(e.2.2.2.2 h).2.2.2];exact (Y _ 1).mpr (.inr (by rw[Ce];omega))
   · have hD:=e.2.2.2.1;rw[J h] at hD;exact Lp hD
 · rcases (Y t Cc).mp e.2.1 with h|hl
   · exact .inl (by rw[h,Bm])
   · exact .inr (Bh Bf (by rw[B6];omega))
lemma Qd {m:ℕ} (hm:2 ≤ m) {R0 R1 D0 B0 A Cc:E}
  (c6:D0∈H m) (b4:Cc∈H (m-2)) (b5:B0∈mD m) (hA:A∈mD (m-2))
  (b1:R0.Monic∧R0.natDegree=m+3) (b0:R1.Monic∧R1.natDegree=m+2):∑ e:G,∑ c1:G,∑ c0:G,Kj m (m-2) (R0+D0*C e+Cc*L1 c1 c0) (R1+B0*C e+A*L1 c1 c0)=2*pw (m-1):=by
 let d0:=λe c1 c0:G=>D0*C e+Cc*L1 c1 c0
 let d1:=λe c1 c0:G=>B0*C e+A*L1 c1 c0
 let f0:=λe c1 c0:G=>R0+D0*C e+Cc*L1 c1 c0
 let f1:=λe c1 c0:G=>R1+B0*C e+A*L1 c1 c0
 have a3:∀ e c1 c0,d0 e c1 c0∈H m∧d1 e c1 c0∈H (m+1):=λe c1 c0=>by
  have h:=Qb (t:=m-2) (by simpa[show m-2+2=m by omega] using c6) b4 (by simpa[show m-2+2=m by omega] using b5) hA e c1 c0;exact ⟨by simpa[show m-2+2=m by omega] using h.1,by simpa[show m-2+3=m+1 by omega] using h.2⟩
 have a2:∀ e c1 c0,(f0 e c1 c0).Monic∧(f0 e c1 c0).natDegree=m+3∧(f1 e c1 c0).Monic∧(f1 e c1 c0).natDegree=m+2:=λe c1 c0=>by
  have a0:=N6 b1.1 b1.2 (Lp (a3 e c1 c0).1);have a1:=N6 b0.1 b0.2 (Lp (a3 e c1 c0).2);exact ⟨by simpa[f0,d0,Ba] using a0.1,by simpa[f0,d0,Ba] using a0.2,
   by simpa[f1,d1,Ba] using a1.1,by simpa[f1,d1,Ba] using a1.2⟩
 have hc:∀ e c1 c0,(d1 e c1 c0).coeff m=e∧(d1 e c1 c0).coeff (m-1)=c1+e*B0.coeff (m-1)∧(d1 e c1 c0).coeff (m-2)=c0+c1*(if 1 ≤ m-2 then A.coeff (m-3) else 0)+e*B0.coeff (m-2):=λe c1 c0=>by
  have h:=Q9 (t:=m-2) (by simpa[show m-2+2=m by omega] using b5) hA e c1 c0;dsimp only[d1];simpa[show m-2+2=m by omega,show m-2+1=m-1 by omega,show m-2 - 1=m-3 by omega] using h
 set q0:=R0.coeff (m+2)+R1.coeff (m+1);let rB:=R0+(X+C q0)*R1
 have a8:∀ e c1 c0 j,m+1 ≤ j→ (f1 e c1 c0).coeff j=R1.coeff j:=λe c1 c0 j hj=>by
  rw[show f1 e c1 c0=R1+d1 e c1 c0 by dsimp[f1,d1];ring,T,(Gh (m+1) _).mp (a3 e c1 c0).2 j hj,B7]
 have c2:∀ e c1 c0,f0 e c1 c0/ₘf1 e c1 c0=X+C q0:=λe c1 c0=>by
  obtain ⟨a6,c7,a5,b7⟩:=a2 e c1 c0;rw[(Ky a6 a5 (by omega)).1,b7,Ip,show m+2-1=m+1 by omega,show (f0 e c1 c0).coeff (m+2)=R0.coeff (m+2) by rw[show f0 e c1 c0=R0+d0 e c1 c0 by dsimp[f0,d0];ring,T,(Gh m _).mp (a3 e c1 c0).1 (m+2) (by omega),B7],a8 e c1 c0 (m+1) Hj]
 have a4:∀ e c1 c0,f0 e c1 c0 %ₘ f1 e c1 c0=rB+d0 e c1 c0+(X+C q0)*d1 e c1 c0:=λe c1 c0=>by
  obtain ⟨a6,c7,a5,b7⟩:=a2 e c1 c0;rw[(Ky a6 a5 (by omega)).2,←(Ky a6 a5 (by omega)).1,c2];dsimp[rB,f0,f1,d0,d1];ring
 let b:=λe:G=>rB.coeff m+e*B0.coeff (m-1)+q0*e
 let g:=λe c1:G=>(R1.coeff m+e)+(rB.coeff (m-1)+c1*(if 1 ≤ m-2 then A.coeff (m-3) else 0)+e*B0.coeff (m-2)+D0.coeff (m-1)*e+q0*(c1+e*B0.coeff (m-1)))+(R1.coeff (m+1)+(c1+b e))*(c1+b e)
 have b3:∀ e c1 c0,(f0 e c1 c0 %ₘ f1 e c1 c0).coeff (m+1)=e+rB.coeff (m+1):=λe c1 c0=>by
  rw[a4,T,T,(Gh m _).mp (a3 e c1 c0).1 (m+1) (by omega),B7];simp only[H0,T,J2,B5,I (by omega:1 ≤ m+1),show m+1-1=m by omega];rw[(Gh (m+1) _).mp (a3 e c1 c0).2 (m+1) Hj,(hc e c1 c0).1];simp;ring
 have b2:∀ e c1 c0,(f0 e c1 c0 %ₘ f1 e c1 c0).coeff m=c1+b e:=λe c1 c0=>by
  rw[a4,T,T,(Gh m _).mp (a3 e c1 c0).1 m Hj,B7];simp only[H0,T,J2,B5,I (by omega:1 ≤ m)];rw[(hc e c1 c0).1,(hc e c1 c0).2.1];dsimp[b];ring
 have b6:m-1 - 1=m-2:=by omega
 have c5:∀ e c1 c0,e+rB.coeff (m+1)=1→ (f1 e c1 c0 %ₘ (f0 e c1 c0 %ₘ f1 e c1 c0)).coeff m=c0+g e c1:=λe c1 c0 c3=>by
  have b9:f0 e c1 c0 %ₘ f1 e c1 c0∈H (m+2):=(a2 e c1 c0).2.2.2▸Gx (a2 e c1 c0).2.2.1
  have a9:(f0 e c1 c0 %ₘ f1 e c1 c0).coeff (m+1)=1:=by rw[b3,c3]
  have a7:(f0 e c1 c0 %ₘ f1 e c1 c0).natDegree=m+1:=Bc (Ea.mpr λj hj=>(Gh (m+2) _).mp b9 j (by omega)) (by rw[a9];exact Ey);have c4:(f0 e c1 c0 %ₘ f1 e c1 c0).Monic:=Mo a7 a9
  have b8:(f0 e c1 c0 %ₘ f1 e c1 c0).coeff (m-1)=c0+(rB.coeff (m-1)+c1*(if 1 ≤ m-2 then A.coeff (m-3) else 0)+e*B0.coeff (m-2)+D0.coeff (m-1)*e+q0*(c1+e*B0.coeff (m-1))):=by rw[a4,T,T,Qa b4 e c1 c0 (by omega)];simp only[H0,T,J2,B5,I (by omega:1 ≤ m-1)];rw[b6,(hc e c1 c0).2.1,(hc e c1 c0).2.2];ring
  rw[(Ky (a2 e c1 c0).2.2.1 c4 (by rw[(a2 e c1 c0).2.2.2,a7])).2,a7];simp only[H0,T,J2,B5,I (by omega:1 ≤ m),I (by omega:1 ≤ m+1),show m+1-1=m by omega];rw[a8 e c1 c0 (m+1) Hj,show (f1 e c1 c0).coeff m=R1.coeff m+e by rw[show f1 e c1 c0=R1+d1 e c1 c0 by dsimp[f1,d1];ring,T,(hc e c1 c0).1],b2,b8];dsimp[g];ring
 simpa[b6] using Q4 (m:=m) (k:=1) (by omega) (.inl rfl) (by omega) f0 f1 (rB.coeff (m+1)) b g a2 b3 b2 c5
lemma Qe {m:ℕ} (hm:3 ≤ m) {R0 R1 D0 B0 A Cc:E}
  (c8:D0∈H (m-1)) (b5:Cc∈H (m-3)) (b6:B0∈mD (m-1)) (hA:A∈mD (m-3))
  (b2:R0.Monic∧R0.natDegree=m+4) (b1:R1.Monic∧R1.natDegree=m+2):∑ e:G,∑ c1:G,∑ c0:G,Kj m (m-3) (R0+D0*C e+Cc*L1 c1 c0) (R1+B0*C e+A*L1 c1 c0)=2*pw (m-1):=by
 let d0:=λe c1 c0:G=>D0*C e+Cc*L1 c1 c0
 let d1:=λe c1 c0:G=>B0*C e+A*L1 c1 c0
 let f0:=λe c1 c0:G=>R0+D0*C e+Cc*L1 c1 c0
 let f1:=λe c1 c0:G=>R1+B0*C e+A*L1 c1 c0
 have a2:∀ e c1 c0,d0 e c1 c0∈H (m-1)∧d1 e c1 c0∈H m:=λe c1 c0=>by
  have h:=Qb (t:=m-3) (by simpa[show m-3+2=m-1 by omega] using c8) b5 (by simpa[show m-3+2=m-1 by omega] using b6) hA e c1 c0;exact ⟨by simpa[show m-3+2=m-1 by omega] using h.1,by simpa[show m-3+3=m by omega] using h.2⟩
 have a3:∀ e c1 c0,(f0 e c1 c0).Monic∧(f0 e c1 c0).natDegree=m+4∧(f1 e c1 c0).Monic∧(f1 e c1 c0).natDegree=m+2:=λe c1 c0=>by
  have a0:=N6 b2.1 b2.2 (Lp (a2 e c1 c0).1);have a1:=N6 b1.1 b1.2 (Lp (a2 e c1 c0).2);exact ⟨by simpa[f0,d0,Ba] using a0.1,by simpa[f0,d0,Ba] using a0.2,
   by simpa[f1,d1,Ba] using a1.1,by simpa[f1,d1,Ba] using a1.2⟩
 have hc:∀ e c1 c0,(d1 e c1 c0).coeff (m-1)=e∧(d1 e c1 c0).coeff (m-2)=c1+e*B0.coeff (m-2)∧(d1 e c1 c0).coeff (m-3)=c0+c1*(if 1 ≤ m-3 then A.coeff (m-4) else 0)+e*B0.coeff (m-3):=λe c1 c0=>by
  have h:=Q9 (t:=m-3) (by simpa[show m-3+2=m-1 by omega] using b6) hA e c1 c0;dsimp only[d1];simpa[show m-3+2=m-1 by omega,show m-3+1=m-2 by omega,show m-3 - 1=m-4 by omega] using h
 set q1:=R0.coeff (m+3)+R1.coeff (m+1);set q0:=R0.coeff (m+2)+q1*R1.coeff (m+1)+R1.coeff m;let rB:=R0+(X^2+C q1*X+C q0)*R1
 have a4:∀ e c1 c0 j,m ≤ j→ (f1 e c1 c0).coeff j=R1.coeff j:=λe c1 c0 j hj=>by
  rw[show f1 e c1 c0=R1+d1 e c1 c0 by dsimp[f1,d1];ring,T,(Gh m _).mp (a2 e c1 c0).2 j hj,B7]
 have c4:∀ e c1 c0,f0 e c1 c0/ₘf1 e c1 c0=X^2+C q1*X+C q0:=λe c1 c0=>by
  obtain ⟨a7,c9,a6,b8⟩:=a3 e c1 c0
  have b9:∀ j ≥ m-1,(f0 e c1 c0).coeff j=R0.coeff j:=λj hj=>by
   rw[show f0 e c1 c0=R0+d0 e c1 c0 by dsimp[f0,d0];ring,T,(Gh (m-1) _).mp (a2 e c1 c0).1 j hj,B7]
  rw[(Kz a7 a6 (by omega)).1,b8,Ip,Ip,show m+2+1=m+3 by omega,show m+2-1=m+1 by omega,Sa,b9 (m+3) (by omega),b9 (m+2) (by omega),a4 e c1 c0 (m+1) (by omega),a4 e c1 c0 m Hj]
 have a5:∀ e c1 c0,f0 e c1 c0 %ₘ f1 e c1 c0=rB+d0 e c1 c0+(X^2+C q1*X+C q0)*d1 e c1 c0:=λe c1 c0=>by
  obtain ⟨a7,c9,a6,b8⟩:=a3 e c1 c0;rw[(Kz a7 a6 (by omega)).2,←(Kz a7 a6 (by omega)).1,c4];dsimp[rB,f0,f1,d0,d1];ring
 have a9:∀ (p:E) (j:ℕ),2 ≤ j→ ((X^2+C q1*X+C q0)*p).coeff j=p.coeff (j-2)+q1*p.coeff (j-1)+q0*p.coeff j:=λp j hj=>by
  rw[H0,H0,T,T,Ej,I hj,show C q1*X*p=X*(C q1*p) by ring,J2,Ip,B5,B5]
 let b:=λe:G=>rB.coeff m+e*B0.coeff (m-2)+q1*e
 let g:=λe c1:G=>R1.coeff m+(rB.coeff (m-1)+c1*(if 1 ≤ m-3 then A.coeff (m-4) else 0)+e*B0.coeff (m-3)+D0.coeff (m-1)*e+q1*(c1+e*B0.coeff (m-2))+q0*e)+(R1.coeff (m+1)+(c1+b e))*(c1+b e)
 have b4:∀ e c1 c0,(f0 e c1 c0 %ₘ f1 e c1 c0).coeff (m+1)=e+rB.coeff (m+1):=λe c1 c0=>by
  rw[a5,T,T,(Gh (m-1) _).mp (a2 e c1 c0).1 (m+1) (by omega),B7,a9 _ _ (by omega),show m+1-2=m-1 by omega,show m+1-1=m by omega,(Gh m _).mp (a2 e c1 c0).2 m Hj,(Gh m _).mp (a2 e c1 c0).2 (m+1) (by omega),(hc e c1 c0).1];simp;ring
 have b3:∀ e c1 c0,(f0 e c1 c0 %ₘ f1 e c1 c0).coeff m=c1+b e:=λe c1 c0=>by
  rw[a5,T,T,(Gh (m-1) _).mp (a2 e c1 c0).1 m (by omega),B7,a9 _ _ (by omega),(Gh m _).mp (a2 e c1 c0).2 m Hj,(hc e c1 c0).1,(hc e c1 c0).2.1];dsimp[b];ring
 have b7:m-1 - 2=m-3:=by omega
 have c7:∀ e c1 c0,e+rB.coeff (m+1)=1→ (f1 e c1 c0 %ₘ (f0 e c1 c0 %ₘ f1 e c1 c0)).coeff m=c0+g e c1:=λe c1 c0 c5=>by
  have c3:f0 e c1 c0 %ₘ f1 e c1 c0∈H (m+2):=(a3 e c1 c0).2.2.2▸Gx (a3 e c1 c0).2.2.1
  have b0:(f0 e c1 c0 %ₘ f1 e c1 c0).coeff (m+1)=1:=by rw[b4,c5]
  have a8:(f0 e c1 c0 %ₘ f1 e c1 c0).natDegree=m+1:=Bc (Ea.mpr λj hj=>(Gh (m+2) _).mp c3 j (by omega)) (by rw[b0];exact Ey);have c6:(f0 e c1 c0 %ₘ f1 e c1 c0).Monic:=Mo a8 b0
  have c2:(f0 e c1 c0 %ₘ f1 e c1 c0).coeff (m-1)=c0+(rB.coeff (m-1)+c1*(if 1 ≤ m-3 then A.coeff (m-4) else 0)+e*B0.coeff (m-3)+D0.coeff (m-1)*e+q1*(c1+e*B0.coeff (m-2))+q0*e):=by rw[a5,T,T,Qa b5 e c1 c0 (by omega),a9 _ _ (by omega),b7,show m-1 - 1=m-2 by omega,(hc e c1 c0).1,(hc e c1 c0).2.1,(hc e c1 c0).2.2];ring
  rw[(Ky (a3 e c1 c0).2.2.1 c6 (by rw[(a3 e c1 c0).2.2.2,a8])).2,a8];simp only[H0,T,J2,B5,I (by omega:1 ≤ m),I (by omega:1 ≤ m+1),show m+1-1=m by omega];rw[a4 e c1 c0 (m+1) (by omega),a4 e c1 c0 m Hj,b3,c2];dsimp[g];ring
 simpa[b7] using Q4 (m:=m) (k:=2) (by omega) (.inr rfl) (by omega) f0 f1 (rB.coeff (m+1)) b g a3 b4 b3 c7
lemma Qf {m:ℕ} {r0 r1 A Cc B D q1:E} (hm:2 ≤ m) (hM:VM (m-2) A Cc B D)
  (d7:r0∈mD (m+1)) (c8:r1∈H (m+1)) (a2:q1∈mD 2):∑ u∈H 2,∑ c∈H 2,Kj m (m-2) (r0*X^2+D*u+Cc*Nx 2 q1 u c) (r1*X^2+B*u+A*Nx 2 q1 u c)=4*(if r1.coeff m=1 then pw (m-1) else pw m):=by
 obtain ⟨c3,d2⟩:=Md d7;obtain ⟨d8,e0⟩:=Md hM.1
 have b7:A.coeff (m-2)=1:=by rw[←e0];exact Cn d8
 rw[Nb];simp_rw[Nb,Nz q1 _ a2];have b6:=Qc hM;rw[Sb] at b6;have b1:(r0*X^2).Monic∧(r0*X^2).natDegree=m+3:=⟨c3.mul (Bd 2),by rw[B8 c3.ne_zero (Bj 2 Bn),d2,B6]⟩
 by_cases a6:r1.coeff m=1
 · rw[I a6]
   have b4:∀ u1:G,∑ u0:G,∑ e:G,∑ h:G,Kj m (m-2) (F2 r0 D Cc q1 u1 u0 e h) (F2 r1 B A q1 u1 u0 e h)=2*pw (m-1):=λu1=>by
    let R0₀:=r0*X^2+D*(C u1*X)+Cc*(C u1*X^3+C (q1.coeff 1*u1)*X^2);let R1₀:=r1*X^2+B*(C u1*X)+A*(C u1*X^3+C (q1.coeff 1*u1)*X^2);obtain ⟨a8,a7⟩:=Q2 hM a2 (Nk u1 0) (Nk 0 0);rw[Nz q1 _ a2] at a8 a7;have d3:R0₀.Monic∧R0₀.natDegree=m+3:=let ha:=N6 b1.1 b1.2 (Lp a8);⟨by simpa[R0₀,L1,E2,Ba] using ha.1,by simpa[R0₀,L1,E2,Ba] using ha.2⟩;have c2:r1.natDegree=m:=Bc (Ea.mpr λj hj=>(Gh (m+1) r1).mp c8 j (by omega)) (by rw[a6];exact Ey);have b9:r1.Monic:=Mo c2 a6;have a3:R1₀.Monic∧R1₀.natDegree=m+2:=let ha:=N6 (b9.mul (Bd 2)) (by rw[B8 b9.ne_zero (Bj 2 Bn),c2,B6]) (by simpa[show m-2+4=m+2 by omega] using a7)
     ⟨by simpa[R1₀,L1,E2,Ba] using ha.1,by simpa[R1₀,L1,E2,Ba] using ha.2⟩
    refine (Sc λu0 _=>Sc λe _=>Sc λh _=>by congr 1<;>(dsimp[F2,R0₀,R1₀,L1,E2];simp only[Ca];ring)).trans
     (Qd hm b6.2 hM.2.1 b6.1 hM.1 d3 a3)
   simp_rw[b4];rw[Nd];ring
 · rw[J a6];have d1:r1.coeff m=0:=(G1 _).resolve_right a6
   have b4:∀ u1:G,∑ u0:G,∑ e:G,∑ h:G,Kj m (m-2) (F2 r0 D Cc q1 u1 u0 e h) (F2 r1 B A q1 u1 u0 e h)=if u1+r1.coeff (m-1)=1 then 4*pw m else 0:=λu1=>by
    let g0:=F2 r0 D Cc q1 u1;let g1:=F2 r1 B A q1 u1
    have b3:∀ u0 e h,(g0 u0 e h).Monic∧(g0 u0 e h).natDegree=m+3∧g1 u0 e h∈H (m+2)∧(g1 u0 e h).coeff (m+1)=u1+r1.coeff (m-1):=λu0 e h=>by
     set R0:=g0 u0 e h;set R1:=g1 u0 e h;obtain ⟨a8,a7⟩:=Q2 hM a2 (Nk u1 u0) (Nk e h);rw[Nz q1 _ a2] at a8 a7;have ha:=N6 b1.1 b1.2 (Lp a8)
     have d0:B*L1 u1 u0∈H m:=by simpa[show m-2+2=m by omega] using Gn hM.2.2.1 (Nk u1 u0)
     have e1:=Q3 ((Y (m-2+1) A).mpr (.inr (by omega))) q1 u1 u0 e h
     have d6:R1.coeff (m+2)=0:=by
      have c9:=Q0 a2 (Nk u1 u0) (Nk e h);rw[Nz q1 _ a2] at c9;dsimp[R1,g1,F2];rw[T,T,J1,I (by omega),show m+2-2=m by omega,d1,(Gh m _).mp d0 (m+2) (by omega),(Gh (m+2) _).mp ((Y (m+2) _).mpr (by
         rcases (Y 4 _).mp c9 with h0|hl
         · exact .inl (by change A*(C u1*X^3+C (u0+q1.coeff 1*u1)*X^2+(C e*X+C h))=0;rw[h0,Bg])
         · exact .inr (Bh Bf (by change A.natDegree+(C u1*X^3+C (u0+q1.coeff 1*u1)*X^2+(C e*X+C h)).natDegree < m+2;omega)))) (m+2) Hj];simp
     have c5:R1∈H (m+3):=by
      rw[show R1=r1*X^2+(B*L1 u1 u0+A*E2 q1 u1 u0 e h) by dsimp[R1,g1,F2];ring];exact Gl ((Y (m+3) _).mpr (by
       rcases (Y (m+1) r1).mp c8 with hz|hl;· exact .inl (by rw[hz,Bm])
       exact .inr (Bh Bf (by rw[B6];omega)))) (Lp a7)
     refine ⟨by simpa[R0,g0,F2,Ba] using ha.1,by simpa[R0,g0,F2,Ba] using ha.2,
      (Gh (m+2) R1).mpr λj hj=>by
       by_cases h2:j=m+2
       · rwa[h2]
       · exact (Gh (m+3) R1).mp c5 j (by omega),
      by dsimp[R1,g1,F2];rw[T,T,J1,I (by omega),show m+1-2=m-1 by omega,(Gh m _).mp d0 (m+1) (by omega),show m+1=m-2+3 by omega,e1.1,b7];simp[E4]⟩
    by_cases a5:u1+r1.coeff (m-1)=1
    · rw[I a5]
      have hu:∀ u0:G,∑ e:G,∑ h:G,Kj m (m-2) (g0 u0 e h) (g1 u0 e h)=2*pw m:=λu0=>by
       set a1:=r0*X^2+D*L1 u1 u0+Cc*(C u1*X^3+C (u0+q1.coeff 1*u1)*X^2);set a0:=r1*X^2+B*L1 u1 u0+A*(C u1*X^3+C (u0+q1.coeff 1*u1)*X^2)
       have c6:∀ e:G,∑ h:G,Kj m (m-2) (a1+Cc*L1 e h) (a0+A*L1 e h)=pw m:=λe=>by
        let q1':=a1.coeff (m+2)+a0.coeff m;let c7:=a1.coeff m+a0.coeff (m-2)+e*(if 1 ≤ m-2 then A.coeff (m-3) else 0)+q1'*(a0.coeff (m-1)+e)+(a1.coeff (m+1)+q1'*a0.coeff m+(a0.coeff (m-1)+e))*a0.coeff m
        have h2':∀ h:G,Kj m (m-2) (a1+Cc*L1 e h) (a0+A*L1 e h)=if h+c7=1 then pw (m+1) else pw (m+2):=λh=>by
         obtain ⟨b8,b2,a4,b0⟩:=b3 u0 e h;rw[show g0 u0 e h=a1+Cc*L1 e h by dsimp[g0,F2,a1,E2];ring] at b8 b2;rw[show g1 u0 e h=a0+A*L1 e h by dsimp[g1,F2,a0,E2];ring] at a4 b0;have a3:(a0+A*L1 e h).natDegree=m+1:=Bc (Ea.mpr λj hj=>(Gh (m+2) _).mp a4 j (by omega)) (by rw[b0,a5];exact Ey);have c4:(a0+A*L1 e h).Monic:=Mo a3 (by rw[b0,a5])
         have b5:∀ j ≥ m,(Cc*L1 e h).coeff j=0:=λj hj=>(Gh m _).mp (by simpa[show m-2+2=m by omega] using Gn hM.2.1 (Nk e h)) j hj
         have d9:∀ j ≥ m,(A*L1 e h).coeff j=0:=λj hj=>by
          rw[Q8,B1 (by omega:A.natDegree < j-1),B1 (by omega:A.natDegree < j)];split_ifs<;>ring
         have d5:(A*L1 e h).coeff (m-1)=e:=by rw[Q8,I (by omega),show m-1 - 1=m-2 by omega,b7,B1 (by omega:A.natDegree < m-1)];simp
         have d4:(A*L1 e h).coeff (m-2)=h+e*(if 1 ≤ m-2 then A.coeff (m-3) else 0):=by
          rw[Q8,b7];by_cases h1:1 ≤ m-2
          · rw[I h1,I h1,show m-2 - 1=m-3 by omega];ring
          · rw[J h1,J h1];ring
         rw[Np b8 c4 (.inr (by omega)) (by omega) a3,(Kz b8 c4 (by omega)).2,a3];simp only[H0,T,C5,B5,Ej,J2,I (by omega:2 ≤ m),I (by omega:1 ≤ m),I (by omega:1 ≤ m+1),I (by omega:2 ≤ m+1),Sa,show m+1-2=m-1 by omega,show m+1+1=m+2 by omega,b5 m Hj,b5 (m+1) (by omega),b5 (m+2) (by omega),d9 m Hj,d5,d4,B7];exact Hg (by dsimp[c7,q1'];rw[show ∀ a b:G,a=b↔a=b from λ _ _=>Iff.rfl];ring_nf) rfl rfl
        simp_rw[h2'];rw[Ng];exact Kh (m:ℤ)
       exact (Sc λe _=>Sc λh _=>by congr 1<;>(dsimp[g0,g1,F2,a1,a0,E2];ring)).trans ((Sc λe _=>c6 e).trans (Nd _))
      dsimp only[g0,g1] at hu;simp_rw[hu];rw[Nd];ring
    · rw[J a5];refine Bv λu0 _=>Bv λe _=>Bv λh _=>?_
      obtain ⟨_,b2,a4,b0⟩:=b3 u0 e h;set R0:=g0 u0 e h;set R1:=g1 u0 e h;rw[Kj];dsimp only;rw[J];rintro ⟨_,hne,hdg⟩;have a9:R1.coeff R1.natDegree=1:=Cn (G9 hne)
      rcases hdg with h1|h2
      · rw[show R1.natDegree=m+2 by change R1.natDegree+1=R0.natDegree at h1;rw[b2] at h1;omega] at a9;rw[(Gh (m+2) _).mp a4 (m+2) Hj] at a9;exact H4 a9
      · rw[show R1.natDegree=m+1 by change R1.natDegree+2=R0.natDegree at h2;rw[b2] at h2;omega,b0] at a9;exact a5 a9
   simp_rw[b4,Nf]
lemma Qg {m:ℕ} {r0 r1 A Cc B D h:E} (hm:3 ≤ m) (hM:VM (m-3) A Cc B D)
  (b3:r0∈mD (m+2)) (b2:r1∈mD m) (a2:h∈mD 2):∑ u∈H 2,∑ c∈H 2,Kj m (m-3) (r0*X^2+D*u+Cc*Nx 2 h u c) (r1*X^2+B*u+A*Nx 2 h u c)=4*pw (m-1):=by
 obtain ⟨a5,a9⟩:=Md b3;obtain ⟨a4,a8⟩:=Md b2;rw[Nb];simp_rw[Nb,Nz h _ a2];have a3:=Qc hM;rw[show m-3+2=m-1 by omega] at a3
 have b4:∀ e:G,∑ u0:G,∑ c1:G,∑ c0:G,Kj m (m-3) (F2 r0 D Cc h e u0 c1 c0) (F2 r1 B A h e u0 c1 c0)=2*pw (m-1):=λe=>by
  let R0₀:=r0*X^2+D*(C e*X)+Cc*(C e*X^3+C (h.coeff 1*e)*X^2);let R1₀:=r1*X^2+B*(C e*X)+A*(C e*X^3+C (h.coeff 1*e)*X^2);obtain ⟨a7,a6⟩:=Q2 hM a2 (Nk e 0) (Nk 0 0);rw[Nz h _ a2] at a7 a6;have a0:=N6 (a5.mul (Bd 2)) (by rw[B8 a5.ne_zero (Bj 2 Bn),a9,B6]) (Lp a7);have a1:=N6 (a4.mul (Bd 2)) (by rw[B8 a4.ne_zero (Bj 2 Bn),a8,B6]) (Lp a6);have b1:R0₀.Monic∧R0₀.natDegree=m+4:=⟨by simpa[R0₀,L1,E2,Ba] using a0.1,by simpa[R0₀,L1,E2,Ba] using a0.2⟩;have b0:R1₀.Monic∧R1₀.natDegree=m+2:=⟨by simpa[R1₀,L1,E2,Ba] using a1.1,by simpa[R1₀,L1,E2,Ba] using a1.2⟩;refine (Sc λu0 _=>Sc λc1 _=>Sc λc0 _=>by congr 1<;>(dsimp[F2,R0₀,R1₀,L1,E2];simp only[Ca];ring)).trans
   (Qe hm a3.2 hM.2.1 a3.1 hM.1 b1 b0)
 simp_rw[b4];rw[Nd];ring
abbrev Qh (e:ℕ) (r D Cc h u c:E):E:=r*X^e+D*u+Cc*Nx e h u c
lemma Qj (m:ℕ) (hm:2 ≤ m) (e:ℕ) (b8:e=1∨e=2) (q1:E) (a4:q1∈mD e):∀ k s:ℕ,k=m-s→ e ≤ s→ s ≤ m→∀ r0 r1 A Cc B D:E,VM (s-e) A Cc B D→ r0∈mD (2*m+1-s)→ r1∈H (2*m+1-s)→∑ u∈H e,∑ c∈H e,Kj m (s-e) (Qh e r0 D Cc q1 u c) (Qh e r1 B A q1 u c)=(2*Kd)^e*Ns m s r0 r1:=by
 intro k;induction k using Hb with
 | h k ih=>
  intro s hk hdas hsm r0 r1 A Cc B D hM hr0 hr1;have hp:=Kf
  by_cases c1:s=m
  · subst c1
    have hr0':r0∈mD (s+1):=by simpa[show 2*s+1-s=s+1 by omega] using hr0
    have hr1':r1∈H (s+1):=by simpa[show 2*s+1-s=s+1 by omega] using hr1
    rcases b8 with rfl|rfl
    · rw[Cb];simp only[Cb,Qh];rw[Q6 (by omega) hM hr0' hr1' a4];simp only[Ns,pw,↓reduceIte];split_ifs
      · rw[show-((s+1:ℕ):ℤ)=-(s:ℤ)+(-1) by omega,Cs hp,E9];field_simp
      · rw[show-((s+2:ℕ):ℤ)=-((s+1:ℕ):ℤ)+(-1) by omega,Cs hp,E9];field_simp
    · rw[Qf hdas hM hr0' hr1' a4];simp only[Ns,pw,↓reduceIte];split_ifs
      · rw[show-((s-1:ℕ):ℤ)=-((s+1:ℕ):ℤ)+2 by omega,Cs hp];norm_cast;ring
      · rw[show-(s:ℤ)=-((s+2:ℕ):ℤ)+2 by omega,Cs hp];norm_cast;ring
  · have b9:s < m:=by omega
    obtain ⟨a2,b1⟩:=Md hr0
    have a3:∀ u c,u∈H e→ c∈H e→(Qh e r0 D Cc q1 u c).Monic∧(Qh e r0 D Cc q1 u c).natDegree=2*m+1-s+e∧B*u+A*Nx e q1 u c∈H (s+e):=λu c hu hc=>by
     obtain ⟨c5,a5⟩:=Q2 hM a4 hu hc;have ha:=N6 (a2.mul (Bd e)) (by rw[B8 a2.ne_zero (Bj e Bn),b1,B6]) (Lp c5);exact ⟨by simpa[Ba] using ha.1,by simpa[Ba] using ha.2,by simpa[show s-e+2*e=s+e by omega] using a5⟩
    by_cases a1:r1≠0∧(r1.natDegree+1=r0.natDegree∨r1.natDegree+2=r0.natDegree)
    · set d:=r0.natDegree-r1.natDegree
      have a9:d=1∨d=2:=by rcases a1.2 with h|h<;>[left;right]<;>omega
      have a0:r1.Monic:=G9 a1.1
      by_cases b0:s+d ≤ m
      · set qn:=r0/ₘr1;set r2:=r0 %ₘ r1;have hM':=Q1 hM (by rcases a9 with h|h<;>omega) ((N4 d qn).mpr (Nm a2 a0 a1.2));rw[show s-e+d=s+d-e by omega] at hM'
        have a6:r2∈H (2*m+1-(s+d)):=by have:=Gx (x:=r0) a0;rwa[show r1.natDegree=2*m+1-(s+d) by omega] at this
        have b5:∀ u c,u∈H e→ c∈H e→ Kj m (s-e) (Qh e r0 D Cc q1 u c) (Qh e r1 B A q1 u c)=Kj m (s+d-e) (Qh e r1 B A q1 u c) (Qh e r2 (B*qn+D) (A*qn+Cc) q1 u c):=λu c hu hc=>by
         obtain ⟨c6,c7,a5⟩:=a3 u c hu hc;set R0:=Qh e r0 D Cc q1 u c;set R1:=Qh e r1 B A q1 u c;set R2:=Qh e r2 (B*qn+D) (A*qn+Cc) q1 u c;have b2:=N6 (a0.mul (Bd e)) (by rw[B8 a0.ne_zero (Bj e Bn),B6]) (Lp a5)
         have a7:R1.Monic:=by simpa[R1,Ba] using b2.1
         have c3:R1.natDegree=2*m+1-(s+d)+e:=by have:=b2.2;simp only[R1,Ba];omega
         have c2:r0=qn*r1+r2:=by rw[Bb,E4];exact (B9 r0 r1).symm
         have b7:R0=qn*R1+R2:=by
          dsimp[R0,R1,R2,Qh];symm
          calc qn*(r1*X^e+B*u+A*Nx e q1 u c)+(r2*X^e+(B*qn+D)*u+(A*qn+Cc)*Nx e q1 u c)
              =(qn*r1+r2)*X^e+D*u+Cc*Nx e q1 u c+((qn*B*u+qn*B*u)+(qn*A*Nx e q1 u c+qn*A*Nx e q1 u c)):=by ring
           _=r0*X^e+D*u+Cc*Nx e q1 u c:=by rw[←c2,G3,G3,B7,B7]
         have b3:R2∈H R1.natDegree:=by
          rw[c3,show R2=r2*X^e+((B*qn+D)*u+(A*qn+Cc)*Nx e q1 u c) by dsimp[R2,Qh];ring]
          have h1':r2*X^e∈H (2*m+1-(s+d)+e):=by
           by_cases h0:r2=0
           · exact Mp (.inl (by rw[h0,Bm]))
           · have hl:=((Y _ r2).mp a6).resolve_left h0;exact Mp (.inr (by rw[B8 h0 (Bj e Bn),B6];omega))
          exact Gl h1' (Lp (Q2 hM' a4 hu hc).2)
         have c0:R0 %ₘ R1=R2:=(Be qn R2 a7 ⟨by rw[Bb,E4,←b7],Gk a7 b3⟩).2;rw[Kj];dsimp only;rw[I ⟨c6.ne_zero,a7.ne_zero,by rcases a9 with h|h<;>[left;right]<;>omega⟩,show s-e+(R0.natDegree-R1.natDegree)=s+d-e by omega,In,In,c0]
         by_cases hc:R2≠0∧(R2.natDegree+1=R1.natDegree∨R2.natDegree+2=R1.natDegree)
         · rw[I hc]
         · rw[J hc];symm;rw[Kj];dsimp only;rw[J];rintro ⟨_,h1,h2⟩;exact hc ⟨h1,h2⟩
        rw[Sc λu hu=>Sc λc hc=>b5 u c hu hc,ih (m-(s+d)) (by rcases a9 with h|h<;>omega) (s+d) rfl (by omega) b0 r1 r2 _ _ _ _ hM' (Mm ⟨a0,by omega⟩) a6,Nt b9 a2 b1 a0 a9 (by omega) b0]
      · have c8:s=m-1:=by omega
        have d0:d=2:=by omega
        have c4:Ns m s r0 r1=pw (m+1):=by simp only[Ns,J (by omega:¬(s=m))];rw[Kj];dsimp only;rw[I ⟨a2.ne_zero,a1.1,a1.2⟩,Ip,show s+(r0.natDegree-r1.natDegree)=m+1 by omega]
        rw[c4];rcases b8 with rfl|rfl
        · rw[show s-1=m-2 by omega] at hM ⊢;simp only[Cb,Qh];rw[Q7 hm hM (by simpa[show 2*m+1-s=m+2 by omega] using hr0) ((N4 m r1).mpr ⟨a0,by omega⟩) a4];dsimp only[pw];rw[show-((m+1:ℕ):ℤ)=-(m:ℤ)+(-1) by omega,Cs hp,E9];field_simp
        · rw[show s-2=m-3 by omega] at hM ⊢;rw[Qg (by omega) hM (by simpa[show 2*m+1-s=m+2 by omega] using hr0) ((N4 m r1).mpr ⟨a0,by omega⟩) a4];dsimp only[pw];rw[show-((m-1:ℕ):ℤ)=-((m+1:ℕ):ℤ)+2 by omega,Cs hp];norm_cast;ring
    · have b6:Ns m s r0 r1=0:=by simp only[Ns,J (by omega:¬(s=m))];rw[Kj];dsimp only;rw[J];rintro ⟨_,h1,h2⟩;exact a1 ⟨h1,h2⟩
      rw[b6,Bg];refine Bv λu hu=>Bv λc hc=>?_
      obtain ⟨_,c7,a5⟩:=a3 u c hu hc
      have b4:Qh e r1 B A q1 u c∈H (2*m+1-s+e-2):=by
       dsimp only[Qh];rw[Ba];refine Gl ?_ (Lp a5)
       by_cases a8:r1=0;· exact Mp (.inl (by rw[a8,Bm]))
       have hl:=((Y _ r1).mp hr1).resolve_left a8
       have c9:r1.natDegree+2 < r0.natDegree:=by by_contra hg;exact a1 ⟨a8,by omega⟩
       exact Mp (.inr (by rw[B8 a8 (Bj e Bn),B6];omega))
      rw[Kj];dsimp only;rw[J];rintro ⟨_,hne,hdg⟩;have:=(Pd b4).resolve_left hne;omega
lemma Qk {pt qt:E} (b8:pt∈mD 3) (b7:qt∈mD 1):∑ u∈H 2,∑ c∈H 2,Kj 1 0 (qt*X^2+u) (((pt*X^2) %ₘ (qt*X^2+u))/ₘX^2*X^2+c)=(2*Kd)^2*Kj 1 0 pt qt:=by
 obtain ⟨b4,b9⟩:=(N4 3 pt).mp b8;obtain ⟨a2,b3⟩:=(N4 1 qt).mp b7
 have b5:Kj 1 0 pt qt=Kd^(-2:ℤ):=by rw[Kj];dsimp only;rw[I ⟨b4.ne_zero,a2.ne_zero,.inr (by omega)⟩,I (by omega),show 0+(pt.natDegree-qt.natDegree)=2 by omega];rfl
 rw[b5,show (2*Kd)^2*Kd^(-2:ℤ)=4 by have:=Kf;rw[show (-2:ℤ)=-((2:ℕ):ℤ) from rfl,Cq,Cr];field_simp;ring];set t0:=qt.coeff 0;set p2:=pt.coeff 2;set p1:=pt.coeff 1;set p0:=pt.coeff 0
 have a6:qt=X+C t0:=by
  ext j;rcases j with _|_|k
  · simp[t0]
  · simp[show qt.coeff 1=1 by rw[←b3];exact a2.coeff_natDegree]
  · rw[B1 (by omega:qt.natDegree < k+2)];simp[Eh]
 have a9:pt=X^3+C p2*X^2+C p1*X+C p0:=by
  ext j;rcases j with _|_|_|_|k
  · simp[p0]
  · simp[p1]
  · simp[p2]
  · simp[show pt.coeff 3=1 by rw[←b9];exact b4.coeff_natDegree]
  · rw[B1 (by omega:pt.natDegree < k+4)];simp
 rw[Nb];simp_rw[Nb]
 have a0:∀ e u0:G,(qt*X^2+L1 e u0).Monic∧(qt*X^2+L1 e u0).natDegree=3:=λe u0=>
  N6 (a2.mul (Bd 2)) (by rw[B8 a2.ne_zero (Bj 2 Bn),b3,B6]) (Lp (Nk e u0))
 have a8:∀ e u0:G,((pt*X^2) %ₘ (qt*X^2+L1 e u0))/ₘX^2=C (u0+(p0+(p2+t0)*e+(p1+e+(p2+t0)*t0)*t0)):=λe u0=>by
  set P0:=qt*X^2+L1 e u0;set a:=p2+t0;set b:=p1+e+a*t0;set Q:=X^2+C a*X+C b
  have c3:(2:E)=0:=by rw[show (2:E)=1+1 by norm_num,←C9 C,←Ca,show (1:G)+1=0 from rfl,C8]
  have a7:pt*X^2+Q*P0=C (u0+(p0+a*e+b*t0))*X^2+L1 (b*e+a*u0) (b*u0):=by rw[a9,show P0=X^3+C t0*X^2+C e*X+C u0 by dsimp[P0,L1];rw[a6];ring];dsimp[Q,a,b,L1];simp only[Ca,map_mul];ring_nf;simp only[c3,Bg,B7]
  have b6:(pt*X^2) %ₘ P0=pt*X^2+Q*P0:=(Be Q (pt*X^2+Q*P0) (a0 e u0).1
   ⟨by rw[E4,Bb P0,G6],Gk (a0 e u0).1 (by
     rw[(a0 e u0).2,a7];exact Gl (Nj _ ((Y 3 (X^2)).mpr (.inr (by simp)))) (Lp (Nk _ _)))⟩).2
  rw[b6,a7];exact J6 _ _ (Nk _ _)
 have a3:∀ k:ℕ,Kd^(-((k+1:ℕ):ℤ))+Kd^(-((k+2:ℕ):ℤ))=Kd^(-(k:ℤ)):=λk=>by
  have hr:=Kh (k:ℤ);simpa[show ((k+1:ℕ):ℤ)=(k:ℤ)+1 by omega,show ((k+2:ℕ):ℤ)=(k:ℤ)+2 by omega] using hr
 have c2:∀ e:G,∑ u0:G,∑ c1:G,∑ c0:G,Kj 1 0 (qt*X^2+L1 e u0) (((pt*X^2) %ₘ (qt*X^2+L1 e u0))/ₘX^2*X^2+L1 c1 c0)=2:=λe=>by
  let a5:=p0+(p2+t0)*e+(p1+e+(p2+t0)*t0)*t0
  have hu:∀ u0:G,∑ c1:G,∑ c0:G,Kj 1 0 (qt*X^2+L1 e u0) (C (u0+a5)*X^2+L1 c1 c0)=if u0+a5=1 then 2*Kd^(-1:ℤ) else 2*Kd^(-2:ℤ):=λu0=>by
   set P0:=qt*X^2+L1 e u0
   have b2:P0=X^3+C t0*X^2+C e*X+C u0:=by dsimp[P0,L1];rw[a6];ring
   by_cases h1:u0+a5=1
   · rw[I h1,h1,C9,C7]
     have b0:∀ c1:G,∑ c0:G,Kj 1 0 P0 (X^2+L1 c1 c0)=Kd^(-1:ℤ):=λc1=>by
      have a4:∀ c0:G,Kj 1 0 P0 (X^2+L1 c1 c0)=if c0+(e+(t0+c1)*c1)=1 then Kd^(-2:ℤ) else Kd^(-3:ℤ):=λc0=>by
       have a1:=N6 (Bd 2) (B6 2) (Nk c1 c0);rw[Np (a0 e u0).1 a1.1 (.inl (by rw[(a0 e u0).2,a1.2])) (by rw[(a0 e u0).2,a1.2]) a1.2,(Ky (a0 e u0).1 a1.1 (by rw[(a0 e u0).2,a1.2])).2,a1.2,I (by omega:1 ≤ 2),show 2-1=1 by omega,show qt*X^2+L1 e u0=X^3+C t0*X^2+C e*X+C u0 from b2,show X^2+L1 c1 c0=X^2+C c1*X+C c0 by dsimp[L1];ring];simp only[H0,H1,T,B5,Cf,Eh,J2,coeff_C,I (by decide:1 ≤ 1),show (1:ℕ)≠2 by decide,show (1:ℕ)≠3 by decide,show (2:ℕ)≠3 by decide,show (1:ℕ)≠0 by decide,show (2:ℕ)≠0 by decide,show (0:ℕ)≠2 by decide,if_true,if_false,C6,Bg,B7,Bu,Nat.reduceSub];exact Hg (by ring_nf) rfl rfl
      simp_rw[a4];rw[Ng];exact a3 1
     simp_rw[b0];exact Nd _
   · rw[J h1,(G1 _).resolve_right h1];simp only[C8,Bm,Bu]
     have a4:∀ c1 c0:G,Kj 1 0 P0 (L1 c1 c0)=if c1=1 then Kd^(-2:ℤ) else 0:=λc1 c0=>by
      by_cases hc1':c1=1
      · rw[I hc1',hc1'];dsimp[L1];rw[C9,C7];have a2:=N6 Cd Bq (Nh c0);rw[Kj];dsimp only;rw[I ⟨(a0 e u0).1.ne_zero,a2.1.ne_zero,.inr (by rw[(a0 e u0).2,a2.2])⟩,I (by rw[(a0 e u0).2,a2.2]),(a0 e u0).2,a2.2];norm_num
      · rw[J hc1',(G1 _).resolve_right hc1'];dsimp[L1];simp only[C8,Bm,Bu];rw[Kj];dsimp only
        rw[J];rintro ⟨_,hne,hdg⟩;rcases (Y 1 (C c0)).mp (Nh c0) with hz|hl;exact hne hz;rw[(a0 e u0).2] at hdg;omega
     simp_rw[a4];have b1:∀ c1:G,∑ _:G,(if c1=1 then Kd^(-2:ℤ) else 0)=if c1=1 then 2*Kd^(-2:ℤ) else 0:=λc1=>by by_cases hc:c1=1<;>simp[hc]
     simp_rw[b1];simp
  simp_rw[a8];have hu':=hu;dsimp[a5] at hu';simp_rw[hu'];rw[Ng]
  have h:=Bp (2*·) (a3 0);dsimp at h;simpa[H1] using h
 simp_rw[c2];rw[Nd];norm_num
lemma Ql {M:ℕ} (hM:1 ≤ M) {s:P3} (hs:s∈Kq M):(2*Kd)⁻¹*(∑ q∈Hn,∑ t∈Kq M,if N q t=s then Kk M t else 0)+((2*Kd)^2)⁻¹*(∑ q∈Hp,∑ t∈Kq M,if N q t=s then Kk M t else 0)=Kk M s:=by
 rcases s with ⟨pt,qt⟩;simp only[Kq,Er,Es] at hs
 obtain ⟨d2,hq⟩:=hs;obtain ⟨a8,d3⟩:=Md d2
 have c2:∀ (e:ℕ) (L:Finset E),(e=1∨e=2)→ (∀ q,q∈L↔q∈mD e)→(∑ q∈L,∑ t∈Kq M,if N q t=(pt,qt) then Kk M t else 0)=if qt∈mD (2*M+1-e) then ∑ u∈H e,∑ c∈H e,Kj M 0 (qt*X^e+u) (((pt*X^e) %ₘ (qt*X^e+u))/ₘX^e*X^e+c) else 0:=λe L a1 hL=>by
  have d7:∀ q∈L,q.natDegree=e:=λq hq=>((N4 e q).mp ((hL q).mp hq)).2
  by_cases a4:qt∈mD (2*M+1-e)
  · rw[I a4];obtain ⟨a0,b0⟩:=Md a4;rw[←sum_product',←sum_filter,←sum_product']
    let f:P3→ E×(P3):=λuc=>let p0:=qt*X^e+uc.1;((pt*X^e)/ₘp0,(p0,((pt*X^e) %ₘ p0)/ₘX^e*X^e+uc.2))
    have a7:∀ u∈H e,(qt*X^e+u).Monic∧(qt*X^e+u).natDegree=2*M+1:=λu hu=>by
     have hm:=N6 (a0.mul (Bd e)) (by rw[B8 a0.ne_zero (Bj e Bn),b0,B6]) (Lp hu);exact ⟨hm.1,by omega⟩
    have e4:∀ u∈H e,(pt*X^e)/ₘ(qt*X^e+u)∈mD e:=λu hu=>by
     have h:=Nm (a8.mul (Bd e)) (a7 u hu).1 (by rw[B8 a8.ne_zero (Bj e Bn),d3,B6,(a7 u hu).2];rcases a1 with rfl|rfl<;>[left;right]<;>omega);exact (N4 e _).mpr ⟨h.1,by rw[h.2,B8 a8.ne_zero (Bj e Bn),d3,B6,(a7 u hu).2];omega⟩
    let Sg:=(H e×ˢH e).filter λuc=>(f uc).2.2∈mD (2*M) ∪ mD (2*M-1)
    have d0:∑ uc∈H e×ˢH e,Kj M 0 (f uc).2.1 (f uc).2.2=∑ uc∈Sg,Kj M 0 (f uc).2.1 (f uc).2.2:=by
     symm;refine C2 (Cy _ _) λ ⟨u,c⟩ huc hn=>?_
     rw[Kj];dsimp only;rw[J];rintro ⟨_,hq0n,hdg⟩;have c3:=(a7 u (Er.mp huc).1).2;exact hn (Ep.mpr ⟨huc,Es.mpr (by
      rcases hdg with h1|h2
      · left;exact Mm ⟨G9 hq0n,by dsimp[f] at h1 ⊢;rw[c3] at h1;omega⟩
      · right;exact Mm ⟨G9 hq0n,by dsimp[f] at h2 ⊢;rw[c3] at h2;omega⟩)⟩)
    rw[d0];symm;refine sum_nbij f
     (λ ⟨u,c⟩ huc=>by
      obtain ⟨c6,c7⟩:=Ep.mp huc;obtain ⟨hu,hc⟩:=Er.mp c6;have b9:=e4 u hu;simp only[Ep,Er,Kq];refine ⟨⟨(hL _).mpr b9,⟨Mm (a7 u hu),c7⟩⟩,?_⟩;rw[N,((N4 e _).mp b9).2];ext1
      · dsimp[f];set p0:=qt*X^e+u;set q:=(pt*X^e)/ₘp0;set r:=(pt*X^e) %ₘ p0
        have a3:q*p0+r=pt*X^e:=by rw[Bb,E4];exact B9 _ p0
        have d9:q*p0+(r/ₘX^e*X^e+c)=pt*X^e+r %ₘ X^e+c:=by
         calc q*p0+(r/ₘX^e*X^e+c)=q*p0+(r/ₘX^e*X^e+r %ₘ X^e)+r %ₘ X^e+c:=by rw[show q*p0+(r/ₘX^e*X^e+r %ₘ X^e)+r %ₘ X^e+c=q*p0+r/ₘX^e*X^e+(r %ₘ X^e+r %ₘ X^e)+c by ring,G3,B7];ring
          _=pt*X^e+r %ₘ X^e+c:=by rw[J7 r e,a3]
        rw[d9,J4,J4,J5,show (r %ₘ X^e)/ₘX^e=0 by ext j;rw[J3,Cw];exact (Gh e _).mp (by simpa[B6] using Gx (x:=r) (Bd e)) _ (by omega),show c/ₘX^e=0 by ext j;rw[J3,Cw];exact (Gh e c).mp hc _ (by omega),B7,B7]
      · dsimp[f];exact J6 qt u hu)
     (λ ⟨_,_⟩ _ ⟨_,_⟩ _ he=>H5 (Ct (Ex (Ex he).2).1)
       (by have h:=Ct (Ex (Ex he).2).1;subst h;exact Ct (Ex (Ex he).2).2))
     (λ ⟨q,⟨p0,q0⟩⟩ hx=>by
      have hx':=E8.mp hx;simp only[Ep,Er,Kq] at hx';obtain ⟨⟨e5,⟨a5,c1⟩⟩,a2⟩:=hx';have h1:=Bp Prod.fst a2;have h2:=Bp Prod.snd a2;simp only[N,d7 q e5] at h1 h2;set u:=p0 %ₘ X^e;set c:=q0 %ₘ X^e;set c':=(q*p0+q0) %ₘ X^e
      have hu:u∈H e:=by simpa[B6] using Gx (x:=p0) (Bd e)
      have hc:c∈H e:=by simpa[B6] using Gx (x:=q0) (Bd e)
      have hc':c'∈H e:=by simpa[B6] using Gx (x:=q*p0+q0) (Bd e)
      have b5:qt*X^e+u=p0:=by rw[←h2];exact J7 p0 e
      have c4:q*p0+(q0+c')=pt*X^e:=by
       have hd:=J7 (q*p0+q0) e;rw[h1] at hd;calc _=(q*p0+q0)+c':=by ring
        _=(pt*X^e+c')+c':=by rw[hd]
        _=_:=G5 _ _
      have c5:q0+c'∈H p0.natDegree:=by
       have hp0d':=(Md a5).2;refine Gl ?_ (Gm (by rcases a1 with rfl|rfl<;>omega) hc')
       rcases Es.mp c1 with h|h<;>exact Mp (.inr (by have:=(Md h).2;omega))
      have a3:=Be q (q0+c') (Md a5).1 ⟨by rw[Bb,E4,c4],Gk (Md a5).1 c5⟩
      have b4:((pt*X^e) %ₘ p0)/ₘX^e*X^e+c=q0:=by rw[a3.2,J4,show c'/ₘX^e=0 by ext j;rw[J3,Cw];exact (Gh e c').mp hc' _ (by omega),B7];exact J7 q0 e
      exact ⟨(u,c),E8.mpr (Ep.mpr ⟨Er.mpr ⟨hu,hc⟩,by dsimp[f];rw[b5,b4];exact c1⟩),by dsimp[f];rw[b5,b4,←a3.1]⟩)
     (λ _ _=>rfl)
  · rw[J a4];refine Bv λq hq=>Bv λ ⟨p0,q0⟩ hpq=>J λhe=>?_
    have d4:=Md (Er.mp hpq).1;have a3:=Bp Prod.snd he;simp only[N,d7 q hq] at a3;have d5:=J9 (k:=e) d4.1 d4.2 (by rcases a1 with rfl|rfl<;>omega);exact a4 (Mm (by rw[←a3];exact ⟨d5.1,by rw[d5.2]⟩))
 rw[c2 1 letters1 (.inl rfl) (λq=>by rw[Jn,N4]),c2 2 letters2 (.inr rfl) (λq=>by rw[Jp,N4])]
 have b7:∀ (e:ℕ) (a1:e=1∨e=2) (b2:e ≤ M) (a4:qt∈mD (2*M+1-e)) (u c:E),u∈H e→((pt*X^e) %ₘ (qt*X^e+u))/ₘX^e*X^e+c=(pt %ₘ qt)*X^e+Nx e (pt/ₘqt) u c:=λe a1 b2 a4 u c hu=>by
  obtain ⟨a0,b0⟩:=Md a4;set q1:=pt/ₘqt;set r2:=pt %ₘ qt;set p0:=qt*X^e+u;have e1:=Nm a8 a0 (by rcases a1 with rfl|rfl<;>[left;right]<;>omega)
  have a5:p0.Monic∧p0.natDegree=2*M+1:=by
   have hm:=N6 (a0.mul (Bd e)) (by rw[B8 a0.ne_zero (Bj e Bn),b0,B6]) (Gm (by rcases a1 with rfl|rfl<;>omega) hu);exact ⟨hm.1,by dsimp[p0];rw[hm.2];omega⟩
  have a3:pt=q1*qt+r2:=by rw[Bb,E4];exact (B9 pt qt).symm
  have e0:(pt*X^e) %ₘ p0=r2*X^e+q1*u:=(Be (f:=pt*X^e) q1 (r2*X^e+q1*u) a5.1 ⟨by
   rw[Bb p0 q1,a3];dsimp[p0];calc _=(q1*qt+r2)*X^e+(q1*u+q1*u):=by ring
    _=_:=by rw[G3,B7],
   Gk a5.1 (by
    rw[a5.2]
    have e3:r2*X^e∈H (2*M+1):=by
     by_cases h0:r2=0
     · exact Mp (.inl (by rw[h0,Bm]))
     · have hl:=(Gf (p:=pt) a0).resolve_left h0;change r2.natDegree < qt.natDegree at hl;exact Mp (.inr (by rw[b0] at hl;rw[B8 h0 (Bj e Bn),B6];omega))
    have e2:q1*u∈H (2*M+1):=by
     rcases (Y e u).mp hu with h0|hl
     · exact Mp (.inl (by rw[h0,Bg]))
     · exact Mp (.inr (Bh Bf (by rw[e1.2];rcases a1 with rfl|rfl<;>omega)))
    exact Gl e3 e2)⟩).2
  rw[e0,J4,J5,H0,Ba];rfl
 have d6:VM 0 1 0 0 1:=⟨(N4 0 1).mpr ⟨monic_one,Ce⟩,(Y 0 0).mpr (.inl rfl),(Y 0 0).mpr (.inl rfl),(Y 1 1).mpr (.inr (by simp)),λ _=> ⟨rfl,rfl,rfl,rfl⟩⟩
 have b6:∀ (e:ℕ) (a1:e=1∨e=2) (a6:qt∈mD (2*M+1-e)) (b2:e ≤ M),((2*Kd)^e)⁻¹*∑ u∈H e,∑ c∈H e,Kj M 0 (qt*X^e+u) (((pt*X^e) %ₘ (qt*X^e+u))/ₘX^e*X^e+c)=Kk M (pt,qt):=λe a1 a6 b2=>by
  have a0:=Md a6;have c0:=(N4 e (pt/ₘqt)).mpr (let h:=Nm a8 a0.1 (by rcases a1 with rfl|rfl<;>[left;right]<;>omega);⟨h.1,by omega⟩);rw[Sc λu hu=>Sc λc _=>by rw[b7 e a1 b2 a6 u c hu]]
  by_cases b8:M=1
  · subst b8;have d8:e=1:=by omega
    subst d8;have a2:=Q6 (m:=1) Hj d6 (by simpa using a6) (by simpa[a0.2] using Gx (x:=pt) a0.1) c0;simp only[Hc,Cb,C7,Bm,B7] at a2 ⊢;rw[a2];unfold Kk;rw[Np a8 a0.1 (.inl (by omega)) (by omega) (by omega)];have hp:=Kf;split_ifs<;>(simp only[Cq,Cr,Cb];field_simp [hp];try ring)
  · have a2:=Qj M (by omega) e a1 (pt/ₘqt) c0 (M-e) e rfl Hj (by omega) qt (pt %ₘ qt) 1 0 0 1 (by simpa using d6) a6 (by simpa[a0.2] using Gx (x:=pt) a0.1);simp only[Hc,C7,Bm,B7,Qh] at a2 ⊢;rw[a2,show Ns M e qt (pt %ₘ qt)=Kk M (pt,qt) by
     unfold Ns Kk;symm;rw[Kj];dsimp only;rw[I ⟨a8.ne_zero,a0.1.ne_zero,by rcases a1 with rfl|rfl<;>[left;right]<;>omega⟩,In,show 0+(pt.natDegree-qt.natDegree)=e by omega]
     by_cases b1:e=M
     · rw[I b1,I b1];exact Hg (Nn a0.1 (by omega)) rfl rfl
     · rw[J b1,J b1]
       by_cases hc:pt %ₘ qt≠0∧((pt %ₘ qt).natDegree+1=qt.natDegree∨(pt %ₘ qt).natDegree+2=qt.natDegree)
       · rw[I hc]
       · rw[J hc];rw[Kj];dsimp only;rw[J];rintro ⟨_,h1,h2⟩;exact hc ⟨h1,h2⟩]
    rw[←C5,Cp (Bj e (Cg (by norm_num:(2:ℝ)≠0) Kf)),C7]
 rcases hq with d1|e6
 · have c8:qt∉mD (2*M+1-2):=λh=>by have:=(Md d1).2;have:=(Md h).2;omega
   have b3:qt∈mD (2*M+1-1):=by simpa using d1
   rw[I b3,J c8,Bg,B7];simpa[Cb] using b6 1 (.inl rfl) b3 hM
 · have c9:qt∉mD (2*M+1-1):=λh=>by have:=(Md e6).2;have:=(Md h).2;omega
   have a9:qt∈mD (2*M+1-2):=by rwa[show 2*M+1-2=2*M-1 by omega]
   rw[J c9,I a9,Bg,Bu]
   by_cases b8:M=1
   · subst b8;rw[Qk d2 a9];unfold Kk;have a0:=Md a9;rw[Kj];dsimp only;rw[I ⟨a8.ne_zero,a0.1.ne_zero,.inr (by omega)⟩,Ip,show 0+(pt.natDegree-qt.natDegree)=2 by omega,←C5,Cp (Bj 2 (Cg (by norm_num:(2:ℝ)≠0) Kf)),C7]
   · exact b6 2 (.inr rfl) a9 (by omega)
lemma Qm {M:ℕ} (hM:1 ≤ M) {l:E} (hl:l∈letters1∨l∈letters2) {t:P3} (e:t∈O M):N l t∈O M:=by
 simp only[O,Ep] at e ⊢;have h:=Kx hM hl e.1;refine ⟨h,?_⟩;rw[←Kn,show Kj M 0 (N l t).1 (N l t).2=Kk M (N l t) from rfl,←Ql hM h]
 have a0:∀ L:Finset E,0 ≤ ∑ q∈L,∑ s∈Kq M,if N q s=N l t then Kk M s else 0:=λL=>C1 λ _ _=>C1 λs _=>by split_ifs;exact Km M 0 s.1 s.2;exact Hj
 have a1:∀ L:Finset E,l∈L→ Kk M t ≤ ∑ q∈L,∑ s∈Kq M,if N q s=N l t then Kk M s else 0:=λL a2=>
  Cv (by simpa[Kk] using C3 (f:=λs=>if N l s=N l t then Kk M s else 0) (λs _=>by split_ifs;exact Km M 0 s.1 s.2;exact Hj) e.1)
   (C3 (f:=λq=>∑ s∈Kq M,if N q s=N l t then Kk M s else 0) (λ _ _=>C1 λs _=>by split_ifs;exact Km M 0 s.1 s.2;exact Hj) a2)
 have hp:=Ke
 rcases hl with h1|h2
 · exact add_pos_of_pos_of_nonneg (Eg (by positivity) (Br e.2 (a1 _ h1))) (Ef (by positivity) (a0 _))
 · exact add_pos_of_nonneg_of_pos (Ef (by positivity) (a0 _)) (Eg (by positivity) (Br e.2 (a1 _ h2)))
abbrev Qn:=G×G
abbrev Qp (p u v:E) (b:Qn):E:=p+C b.2*u+C b.1*v
abbrev Qq (p:E) (a:G):E:=p*X^2+C a*X
abbrev Qr (q:E) (b:Qn):E:=q*X^3+C b.2*X^2+C b.1*X
lemma Qs {x y:G} (h:x+y=0):x=y:=by revert x y;decide
lemma Qt (t:G):t+1≠t:=λe=>by rcases G1 t with rfl|rfl<;>simp[G2] at e
lemma Qu {x y:G} (h:x+y=1):x=y+1:=by have:=Bp (·+y) h;simp only[Ba,G2,B7] at this;rwa[E4] at this
lemma Qv (p:E) (x:G) (k:ℕ) (e:1 ≤ k):(p+C x)/ₘX^k=p/ₘX^k:=by ext j;rw[J3,J3,T,coeff_C,In,B7]
lemma Qw (p:E):(p+1)/ₘX=p/ₘX:=by simpa using Qv p 1 1 Hj
lemma Qx (p:E):(p*X)/ₘX=p:=by rw[←Cb X];exact J5 p 1
lemma Qy (p:E) (a:G):Qq p a/ₘX=p*X+C a:=by rw[show Qq p a=(p*X+C a)*X by dsimp[Qq];ring];exact Qx _
lemma Qz (q:E) (b:Qn):Qr q b/ₘX=q*X^2+C b.2*X+C b.1:=by rw[show Qr q b=(q*X^2+C b.2*X+C b.1)*X by dsimp[Qr];ring];exact Qx _
lemma R3 (q:E) (b:Qn):Qr q b/ₘX^2=q*X+C b.2:=by rw[show Qr q b=(q*X+C b.2)*X^2+C b.1*X by dsimp[Qr];ring];exact J6 _ _ (Nj _ ((Y 2 X).mpr (.inr (by simp))))
lemma R4 (p:E) (a:G):Qq p a/ₘX^2=p:=J6 _ _ (Nj _ ((Y 2 X).mpr (.inr (by simp))))
lemma R5 (a:G):C a*X∈H 2:=Nj _ ((Y 2 X).mpr (.inr (by simp)))
lemma R6 {r0 e:E} (h0:r0.Monic) (h1:e.Monic)
 (a4:e.natDegree+1=r0.natDegree∨e.natDegree+2=r0.natDegree) (a8:4 ≤ e.natDegree):let q:=r0/ₘe;let a0:=(q*(e %ₘ X^2))/ₘX^2
 a0∈H (r0.natDegree-e.natDegree)∧(r0/ₘX^2) %ₘ (e/ₘX^2)=(r0 %ₘ e)/ₘX^2+a0:=by
 intro q a0;set da:=r0.natDegree-e.natDegree;have a2:=J9 (k:=2) h1 rfl (by omega);have a6:=Nm h0 h1 a4
 have a3:a0∈H da:=(Y da a0).mpr <| by
  by_cases he:a0=0;· exact .inl he
  right;by_contra hg;have a1:=Bk.mpr he;rw[leadingCoeff,J3] at a1
  have a7:e %ₘ X^2∈H 2:=by simpa[B6] using Gx (x:=e) (Bd 2)
  rcases (Y 2 _).mp a7 with hz|hl
  · exact a1 (by rw[hz,Bg,Cw])
  · exact a1 (B1 (Bh Bf (by rw[a6.2];omega)))
 refine ⟨a3,(Be q ((r0 %ₘ e)/ₘX^2+a0) a2.1 ⟨?_,Gk a2.1 ?_⟩).2⟩
 · have hd:=Bp (·/ₘX^2) (B9 r0 e);rw[J4] at hd
   have a5:(e*q)/ₘX^2=q*(e/ₘX^2)+a0:=by
    conv_lhs=>rw[←J7 e 2,H0,show e/ₘX^2*X^2*q=(q*(e/ₘX^2))*X^2 by ring,Bb (e %ₘ X^2) q]
    rw[J4,J5]
   rw[a5] at hd;rw[←hd];ring
 · rw[a2.2];refine Gl ?_ (Gm (by rcases a4 with h|h<;>omega) a3)
   refine Mp ?_;by_cases hz:(r0 %ₘ e)/ₘX^2=0;· exact .inl hz
   right;by_contra hg;have a1:=Bk.mpr hz;rw[leadingCoeff,J3] at a1
   rcases Gf (p:=r0) h1 with h0'|hl'
   · exact a1 (by rw[h0',Cw])
   · exact a1 (Cz)
lemma R7 {m s:ℕ} {r0 r1:E} (hm:2 ≤ m) (hs:s ≤ m-1) (h0:r0.Monic) (h1:r1.Monic)
 (b2:r0.natDegree=2*m+1-s) (e:r1.natDegree+1=r0.natDegree∨r1.natDegree+2=r0.natDegree):Kl m s r0 r1→ Kl (m-1) s (r0/ₘX^2) (r1/ₘX^2):=by
 intro a3;have a8:=J9 (k:=2) h0 b2 (by omega);have a4:=J9 (k:=2) h1 rfl (by rcases e with h|h<;>omega);rw[Kp] at a3 ⊢;dsimp only at a3 ⊢;refine ⟨a8.1.ne_zero,a4.1.ne_zero,by rcases e with h|h<;>[left;right]<;>omega,?_⟩;rw[show (r0/ₘX^2).natDegree-(r1/ₘX^2).natDegree=r0.natDegree-r1.natDegree by rw[a8.2,a4.2];rcases e with h|h<;>omega]
 by_cases a7:m-1 ≤ s+(r0.natDegree-r1.natDegree);· rw[I a7];trivial
 rw[J a7];rw[In] at a3;obtain ⟨_,_,_,b1,a1,b0⟩:=a3;have a5:=G9 b1;have a0:=J9 (k:=2) a5 rfl (by rcases a1 with h|h<;>omega);obtain ⟨a6,a9⟩:=R6 h0 h1 e (by rcases e with h|h<;>omega);have a2:=N6 a0.1 a0.2 (Gm (by rcases a1 with h|h<;>rcases e with h'|h'<;>omega) a6);rw[a9];refine ⟨a2.1.ne_zero,by rw[a2.2];rcases a1 with h|h<;>[left;right]<;>omega,?_⟩;exact (N1 (m:=m-1) (s:=s+(r0.natDegree-r1.natDegree)) (by omega) a4.1 a4.1 a0.1 a2.1
  (by rcases e with h|h<;>omega) (by rcases e with h|h<;>omega) (by rw[a2.2,a0.2]) (λ _ _=>rfl)
  (λj hj=>by rw[T,Pi a6 j (by rcases e with h|h<;>omega),B7])).mp
  (R7 hm (by rcases e with h|h<;>omega) h1 a5 (by rcases e with h|h<;>omega) a1 b0)
termination_by m-s
decreasing_by rcases e with h|h<;>omega
lemma R8 {m:ℕ} (hm:2 ≤ m) {pq:P3} (h:pq∈O m):(pq.1/ₘX^2,pq.2/ₘX^2)∈O (m-1):=by
 simp only[O,Kq,Ep,Er,Es,N4] at h ⊢;obtain ⟨⟨⟨a0,a1⟩,hq⟩,a5⟩:=h;have a4:=J9 (k:=2) a0 a1 (by omega)
 rcases hq with ⟨e,a3⟩|⟨e,a3⟩<;>have a2:=J9 (k:=2) e a3 (by omega)
 · exact ⟨⟨⟨a4.1,by omega⟩,.inl ⟨a2.1,by omega⟩⟩,R7 hm (by omega) a0 e a1 (.inl (by omega)) a5⟩
 · exact ⟨⟨⟨a4.1,by omega⟩,.inr ⟨a2.1,by omega⟩⟩,R7 hm (by omega) a0 e a1 (.inr (by omega)) a5⟩
lemma R9 {p u v:E} {s:ℕ} (hp:p.Monic) (e:s+3 ≤ p.natDegree)
 (hu:u∈H (s+3)) (h:v∈H (s+2)) (b:Qn):(Qp p u v b).Monic∧(Qp p u v b).natDegree=p.natDegree:=by
 dsimp[Qp];rw[Ba];exact N6 hp rfl (Gm e (Gl (Nj _ hu) (Lp (Nj _ h))))
lemma Ra {m s s':ℕ} {r0 r1 r2 u0 v0 u1 v1 u2 v2:E}
 (h1:r1.Monic) (d0:r0.natDegree=2*m+1-s)
 (b1:r1.natDegree+1=r0.natDegree∨r1.natDegree+2=r0.natDegree)
 (c2:u2∈mD (s'+2)) (c1:v2∈mD (s'+1)) (c9:¬m ≤ s') (a7:s'=m-1)
 (a8:s'=s+(r0.natDegree-r1.natDegree))
 (a4:∀ b:Qn,(Qp r0 u0 v0 b).Monic∧(Qp r0 u0 v0 b).natDegree=r0.natDegree)
 (a2:∀ b:Qn,(Qp r1 u1 v1 b).Monic∧(Qp r1 u1 v1 b).natDegree=r1.natDegree)
 (b9:∀ b:Qn,Qp r0 u0 v0 b %ₘ Qp r1 u1 v1 b=Qp r2 u2 v2 b)
 (a6:r2=r0 %ₘ r1):3 ≤ (univ.filter λb:Qn=>Kl m s (Qp r0 u0 v0 b) (Qp r1 u1 v1 b)).card:=by
 have a5:r1.natDegree=m+2:=by rcases b1 with h|h<;>omega
 obtain ⟨b6,c7⟩:=Md c2;obtain ⟨b5,c6⟩:=Md c1;let b0:Qn:=(r2.coeff m+r2.coeff (m+1)*u2.coeff m,r2.coeff (m+1))
 have b7:univ.erase b0 ⊆ univ.filter λb:Qn=>Kl m s (Qp r0 u0 v0 b) (Qp r1 u1 v1 b):=λb hb=>Ep.mpr ⟨Hm _,by
  have c3:=(Cj.mp hb).1;rw[Kp];dsimp only;refine ⟨(a4 b).1.ne_zero,(a2 b).1.ne_zero,by rw[(a4 b).2,(a2 b).2];exact b1,?_⟩;rw[J (by rw[(a4 b).2,(a2 b).2];omega),b9 b];set e:=Qp r2 u2 v2 b;have c0:e∈H (m+2):=Gl (Gl (a6▸a5▸Gx h1) (Nj _ ((Y (m+2) u2).mpr (.inr (by omega)))))
   (Lp (Nj _ ((Y (m+1) v2).mpr (.inr (by omega)))))
  have c4:e.coeff (m+1)=r2.coeff (m+1)+b.2:=by dsimp[e,Qp];rw[T,T,B5,B5,show u2.coeff (m+1)=1 by rw[show m+1=u2.natDegree by omega];exact Cn b6,B1 (by omega:v2.natDegree < m+1)];simp
  have c5:e.coeff m=r2.coeff m+b.2*u2.coeff m+b.1:=by dsimp[e,Qp];rw[T,T,B5,B5,show v2.coeff m=1 by rw[show m=v2.natDegree by omega];exact b5.coeff_natDegree];simp
  have a9:e.coeff (m+1)=1∨e.coeff m=1:=by by_contra hall0;push Not at hall0;have b3:=(G1 _).resolve_right hall0.1;have b4:=(G1 _).resolve_right hall0.2;have b2:b.2=b0.2:=Qs (by rw[c4,E4] at b3;exact b3);exact c3 (H5 (Qs (by rw[c5,b2,E4] at b4;exact b4)) b2)
  have a0:e≠0:=λhz=>by simp[hz] at a9
  have a1:e.natDegree+1=(Qp r1 u1 v1 b).natDegree∨e.natDegree+2=(Qp r1 u1 v1 b).natDegree:=by
   rw[(a2 b).2,a5];have hl:=((Y (m+2) e).mp c0).resolve_left a0
   by_cases ht:e.coeff (m+1)=1
   · left;have:=C4 (by rw[ht];exact Ey:e.coeff (m+1)≠0);omega
   · right;have:=C4 (by rw[Rl a9 ht];exact Ey:e.coeff m≠0)
     have c8:e.natDegree ≤ m:=by by_contra hg;exact Bk.mpr a0 (by rw[leadingCoeff,show e.natDegree=m+1 by omega];exact (G1 _).resolve_right ht)
     omega
  have b8:s+((Qp r0 u0 v0 b).natDegree-(Qp r1 u1 v1 b).natDegree)=s':=by rw[(a4 b).2,(a2 b).2,a8]
  exact ⟨a0,a1,by rw[Kp];exact ⟨(a2 b).1.ne_zero,a0,a1,by rw[I (by rw[b8,a7];rcases a1 with h|h<;>omega)];trivial⟩⟩⟩
 have a3:=E3 b7;rw[Ch (Hm b0)] at a3;simp at a3;exact a3
lemma Rb {m s s':ℕ} {r0 e r2 u0 v0 u1 v1 u2 v2:E}
  (hm:2 ≤ m) (h0:r0.Monic) (h1:e.Monic) (d0:r0.natDegree=2*m+1-s)
  (a1:e.natDegree+1=r0.natDegree∨e.natDegree+2=r0.natDegree)
  (c7:u1.natDegree=s+2) (c6:v1.natDegree=s+1)
  (c4:u2∈mD (s'+2)) (c3:v2∈mD (s'+1)) (d7:¬m ≤ s') (d3:s'≠m-1)
  (b9:s'=s+(r0.natDegree-e.natDegree)) (d2:s ≤ m-2)
  (b3:∀ b:Qn,(Qp r0 u0 v0 b).Monic∧(Qp r0 u0 v0 b).natDegree=r0.natDegree)
  (a9:∀ b:Qn,(Qp e u1 v1 b).Monic∧(Qp e u1 v1 b).natDegree=e.natDegree)
  (c9:∀ b:Qn,Qp r0 u0 v0 b %ₘ Qp e u1 v1 b=Qp r2 u2 v2 b)
  (a2:r2=r0 %ₘ e)
  (b1:Kl (m-1) s (r0/ₘX^2) (e/ₘX^2))
  (b4:∀ r2':E,r2'.Monic→ e.natDegree=2*m+1-s'→(r2'.natDegree+1=e.natDegree∨r2'.natDegree+2=e.natDegree)→ u2∈mD (s'+2)→ v2∈mD (s'+1)→ u1∈H (s'+2)→ v1∈H (s'+1)→ Kl (m-1) s' (e/ₘX^2) (r2'/ₘX^2)→ 3 ≤ (univ.filter λb:Qn=>Kl m s' (Qp e u1 v1 b) (Qp r2' u2 v2 b)).card):3 ≤ (univ.filter λb:Qn=>Kl m s (Qp r0 u0 v0 b) (Qp e u1 v1 b)).card:=by
 rw[Kp] at b1;dsimp only at b1;have d1:=J9 (k:=2) h0 d0 (by omega);have a4:=J9 (k:=2) h1 rfl (by rcases a1 with h|h<;>omega);rw[J (by rcases a1 with h|h<;>omega)] at b1;obtain ⟨_,_,_,c0,a6,b5⟩:=b1;rw[a4.2] at a6;obtain ⟨b7,a5⟩:=R6 h0 h1 a1 (by rcases a1 with h|h<;>omega)
 have a8:∀ j ≥ e.natDegree-4,((r0/ₘX^2) %ₘ (e/ₘX^2)).coeff j=r2.coeff (j+2):=λj hj=>by
  rw[a2,a5,T,Pi b7 j (by rcases a1 with h|h<;>omega),B7,J3]
 have b0:=Gf (p:=r0) h1;have a7:=G9 c0
 have a0:r2.Monic∧(r2.natDegree+1=e.natDegree∨r2.natDegree+2=e.natDegree)∧((r0/ₘX^2) %ₘ (e/ₘX^2)).natDegree=r2.natDegree-2:=by
  rcases a6 with d9|d8
  · have b2:r2.coeff (e.natDegree-1)=1:=by
     have:=a8 (e.natDegree-3) (by omega);rw[show e.natDegree-3+2=e.natDegree-1 by omega] at this;rw[←this,show e.natDegree-3=((r0/ₘX^2) %ₘ (e/ₘX^2)).natDegree by omega];exact Cn a7
    have a3:r2≠0:=λhz=>by simp[hz] at b2
    have c1:=(a2▸b0).resolve_left a3;have c2:=C4 (by rw[b2];exact Ey:r2.coeff _≠0);exact ⟨G9 a3,.inl (by omega),by omega⟩
  · have b2:r2.coeff (e.natDegree-1)=0:=by
     have:=a8 (e.natDegree-3) (by omega);rw[show e.natDegree-3+2=e.natDegree-1 by omega] at this;rw[←this];exact Cz
    have c5:r2.coeff (e.natDegree-2)=1:=by have:=a8 (e.natDegree-4) (by omega);rw[show e.natDegree-4+2=e.natDegree-2 by omega] at this;rw[←this,show e.natDegree-4=((r0/ₘX^2) %ₘ (e/ₘX^2)).natDegree by omega];exact Cn a7
    have a3:r2≠0:=λhz=>by simp[hz] at c5
    have c1:=(a2▸b0).resolve_left a3;have c2:=C4 (by rw[c5];exact Ey:r2.coeff _≠0)
    have d6:r2.natDegree ≤ e.natDegree-2:=by by_contra hg;exact Bk.mpr a3 (by rw[leadingCoeff,show r2.natDegree=e.natDegree-1 by omega];exact b2)
    exact ⟨G9 a3,.inr (by omega),by omega⟩
 have b6:=J9 (k:=2) a0.1 rfl (by rcases a0.2.1 with h|h<;>omega)
 have hrec':Kl (m-1) s' (e/ₘX^2) (r2/ₘX^2):=by
  have c8:s+((r0/ₘX^2).natDegree-(e/ₘX^2).natDegree)=s':=by rw[d1.2,a4.2];rcases a1 with h|h<;>omega
  rw[c8] at b5;exact (N1 (m:=m-1) (s:=s') (by rcases a1 with h|h<;>omega) a4.1 a4.1 a7 b6.1
   (by rw[a4.2];rcases a1 with h|h<;>omega) (by rw[a4.2];rcases a6 with h|h<;>rcases a1 with h'|h'<;>omega)
   (a0.2.2.trans b6.2.symm) (λ _ _=>rfl)
   (λj hj=>by rw[a2,a5,T,Pi b7 j (by rcases a1 with h|h<;>rcases a0.2.1 with h'|h'<;>omega),B7])).mp b5
 refine Cv (b4 r2 a0.1 (by rcases a1 with h|h<;>omega) a0.2.1 c4 c3
  ((Y (s'+2) u1).mpr (.inr (by rw[c7];rcases a1 with h|h<;>omega)))
  ((Y (s'+1) v1).mpr (.inr (by rw[c6];rcases a1 with h|h<;>omega))) hrec') (E3 λb hb=>?_)
 rw[Ep] at hb ⊢;refine ⟨Hm _,?_⟩;rw[Kp];dsimp only;have d5:=(Md c4).2;have d4:=(Md c3).2;have b8:=R9 (s:=s') a0.1 (by rcases a0.2.1 with h|h<;>omega)
  ((Y (s'+3) u2).mpr (.inr (by omega))) ((Y (s'+2) v2).mpr (.inr (by omega))) b
 refine ⟨(b3 b).1.ne_zero,(a9 b).1.ne_zero,by rw[(b3 b).2,(a9 b).2];exact a1,?_⟩
 rw[J (by rw[(b3 b).2,(a9 b).2];omega),c9 b];exact ⟨b8.1.ne_zero,by rw[b8.2,(a9 b).2];exact a0.2.1,by rw[show s+((Qp r0 u0 v0 b).natDegree-(Qp e u1 v1 b).natDegree)=s' by rw[(b3 b).2,(a9 b).2,b9]];exact hb.2⟩
lemma Rc {m:ℕ} (hm:2 ≤ m):∀ (d s:ℕ) {r0 e u0 v0 u1 v1:E},m-s=d→ s ≤ m-2→ r0.Monic→ e.Monic→ r0.natDegree=2*m+1-s→(e.natDegree+1=r0.natDegree∨e.natDegree+2=r0.natDegree)→ u1∈mD (s+2)→ v1∈mD (s+1)→ u0∈H (s+2)→ v0∈H (s+1)→ Kl (m-1) s (r0/ₘX^2) (e/ₘX^2)→ 3 ≤ (univ.filter λb:Qn=>Kl m s (Qp r0 u0 v0 b) (Qp e u1 v1 b)).card:=by
 intro d;induction d using Hb with
 | h d ih=>
  intro s r0 e u0 v0 u1 v1 hd hs h0 h1 hd0 hda hu1 hv1 hu0 hv0 hin
  set da:=r0.natDegree-e.natDegree;obtain ⟨b2,a7⟩:=Md hu1;obtain ⟨b1,a6⟩:=Md hv1;have a1:=R9 (s:=s) h0 (by rw[hd0];omega) (Lp hu0) (Lp hv0);have a0:=R9 (s:=s) h1 (by rcases hda with h|h<;>omega) ((Y (s+3) u1).mpr (.inr (by omega))) ((Y (s+2) v1).mpr (.inr (by omega)))
  by_cases c2:m ≤ s+da
  · have b4:univ.filter (λb:Qn=>Kl m s (Qp r0 u0 v0 b) (Qp e u1 v1 b))=univ:=by
     ext b;simp only[Ep,Hm,Hf,iff_true];rw[Kp];exact ⟨(a1 b).1.ne_zero,(a0 b).1.ne_zero,by rw[(a1 b).2,(a0 b).2];exact hda,by rw[I (by rw[(a1 b).2,(a0 b).2];omega)];trivial⟩
    rw[b4];simp
  · set s':=s+da;set q:=r0/ₘe;set r2:=r0 %ₘ e;have a5:=Nm h0 h1 hda;set u2:=u0+q*u1;set v2:=v0+q*v1
    have a9:∀ (w0 w1:E) (k:ℕ),w1.Monic→ w1.natDegree=s+k→ w0∈H (s+k)→ w0+q*w1∈mD (s'+k):=λw0 w1 k b0 b8 b5=>Mm <| by
      have ha:=N6 (a5.1.mul b0) (by rw[B8 a5.1.ne_zero b0.ne_zero,a5.2,b8];omega:(q*w1).natDegree=s'+k) (Lp b5);exact ⟨by simpa[E4 w0] using ha.1,by simpa[E4 w0] using ha.2⟩
    have a4:u2∈mD (s'+2):=a9 u0 u1 2 b2 a7 hu0;have a3:v2∈mD (s'+1):=a9 v0 v1 1 b1 a6 hv0
    have a8:∀ b:Qn,Qp r0 u0 v0 b %ₘ Qp e u1 v1 b=Qp r2 u2 v2 b:=λb=>by
     have b3:r0=q*e+r2:=by rw[Bb,E4];exact (B9 r0 e).symm
     have heq:Qp r0 u0 v0 b=q*Qp e u1 v1 b+Qp r2 u2 v2 b:=by
      dsimp[Qp,u2,v2];symm
      calc q*(e+C b.2*u1+C b.1*v1)+(r2+C b.2*(u0+q*u1)+C b.1*(v0+q*v1))
          =(q*e+r2)+C b.2*u0+C b.1*v0+((C b.2*q*u1+C b.2*q*u1)+(C b.1*q*v1+C b.1*q*v1)):=by ring
       _=r0+C b.2*u0+C b.1*v0:=by rw[←b3,G3,G3,B7,B7]
     refine (Be q _ (a0 b).1 ⟨by rw[Bb _ q,E4,←heq],Gk (a0 b).1 ?_⟩).2
     rw[(a0 b).2];dsimp[Qp];rw[Ba];exact Gl (Gx h1) (Gm (by rcases hda with h|h<;>omega)
      (Gl (Nj _ ((Y (s'+3) u2).mpr (.inr (by rw[(Md a4).2];omega)))) (Lp (Nj _ ((Y (s'+2) v2).mpr (.inr (by rw[(Md a3).2];omega)))))))
    by_cases a2:s'=m-1
    · exact Ra h1 hd0 hda a4 a3 (by omega) a2 rfl a1 a0 a8 rfl
    · exact Rb hm h0 h1 hd0 hda a7 a6 a4 a3 (by omega) a2 rfl hs a1 a0 a8 rfl hin
       λr2' b9 c1 c0 hu2' hv2' b7 b6 hr'=>ih (m-s') (by rcases hda with h|h<;>omega) s' rfl (by omega) h1 b9 c1 c0 hu2' hv2' b7 b6 hr'
lemma Rd {m:ℕ} (hm:2 ≤ m) {p' q' p:E}
  (hs':(p',q')∈O (m-1)) (hp:p∈mD (2*m+1)) (a4:p/ₘX^2=p'):3 ≤ (univ.filter λb:Qn=>(p,Qr (q'/ₘX) b)∈O m).card:=by
 simp only[O,Kq,Ep,Er,Es,N4] at hs';obtain ⟨⟨⟨a3,b0⟩,hq'⟩,hin'⟩:=hs';obtain ⟨a7,a8⟩:=Md hp;set r1:=(q'/ₘX)*X^3
 have a1:(q'/ₘX).Monic∧(q'/ₘX).natDegree=q'.natDegree-1:=by
  rcases hq' with ⟨h1,h2⟩|⟨h1,h2⟩<;>(have:=J9 (k:=1) h1 h2 (by omega);exact ⟨by simpa using this.1,by simpa[h2] using this.2⟩)
 have a9:r1.natDegree=q'.natDegree+2:=by dsimp[r1];rw[B8 a1.1.ne_zero (Bj 3 Bn),B6,a1.2];rcases hq' with ⟨_,h2⟩|⟨_,h2⟩<;>omega
 have e:r1.Monic∧(r1.natDegree=2*m∨r1.natDegree=2*m-1):=⟨a1.1.mul (Bd 3),by rcases hq' with ⟨_,h2⟩|⟨_,h2⟩<;>[left;right]<;>omega⟩
 have a5:Kl (m-1) 0 (p/ₘX^2) (r1/ₘX^2):=by
  rw[a4]
  have a0:q'.Monic∧(q'.natDegree=2*m-2∨q'.natDegree=2*m-3):=by
   rcases hq' with ⟨h1,h2⟩|⟨h1,h2⟩<;>[exact ⟨h1,.inl (by omega)⟩;exact ⟨h1,.inr (by omega)⟩]
  have a2:=J9 (k:=2) e.1 rfl (by rcases e.2 with h|h<;>omega);exact (N1 (m:=m-1) (s:=0) (by omega) a3 a3 a0.1 a2.1 (by omega) (by rw[b0];rcases a0.2 with h|h<;>omega)
   (by rw[a2.2,a9];omega) (λ _ _=>rfl)
   (λj hj=>by rw[J3];change q'.coeff j=((q'/ₘX)*X^3).coeff (j+2);rw[J1,I (by omega),show q'/ₘX=q'/ₘX^1 by simp,J3];congr 1;omega)).mp hin'
 refine Cv (Rc hm m 0 rfl (by omega) a7 e.1 a8 (by rcases e.2 with h|h<;>[left;right]<;>omega)
   ((N4 2 (X^2)).mpr ⟨Bd 2,B6 2⟩) ((N4 1 X).mpr ⟨Cd,Bq⟩)
   ((Y 2 0).mpr (.inl rfl)) ((Y 1 0).mpr (.inl rfl)) a5)
  (E3 λb hb=>by
   simp only[Ep,Hm,Hf,O,Kq,Er,Es,N4] at hb ⊢;have a6:=R9 e.1 (by rcases e.2 with h|h<;>omega) ((Y 3 (X^2)).mpr (.inr (by simp))) ((Y 2 X).mpr (.inr (by simp))) b;exact ⟨⟨⟨a7,a8⟩,by rcases e.2 with h|h<;>[left;right]<;>exact ⟨a6.1,by rw[a6.2];omega⟩⟩,by simpa[Qp,Qr,r1] using hb⟩)
lemma Re {m:ℕ} (hm:1 ≤ m) {p q:E} (h:(p,q)∈O m):(p+1,q)∈O m:=by
 simp only[O,Kq,Ep,Er,Es,N4] at h ⊢;obtain ⟨⟨⟨a0,a3⟩,hq⟩,a1⟩:=h;have h1:=Gd a0 (q:=1) (.inr (by simp;omega))
 have e:q.Monic:=by rcases hq with ⟨h,_⟩|⟨h,_⟩<;>exact h
 have a2:p.natDegree-q.natDegree=1∨p.natDegree-q.natDegree=2:=by rcases hq with ⟨_,d⟩|⟨_,d⟩<;>[left;right]<;>omega
 exact ⟨⟨⟨h1.1,by omega⟩,hq⟩,(N1 (m:=m) (s:=0) (by omega) a0 h1.1 e e (by omega) (by omega) rfl
  (λj hj=>by rw[T,coeff_one,J (by rcases a2 with h'|h'<;>omega),B7]) (λ _ _=>rfl)).mp a1⟩
lemma Rf {m:ℕ} (hm:1 ≤ m) {p q:E} (h:(p,q)∈O m):(p,q+1)∈O m:=by
 simp only[O,Kq,Ep,Er,Es,N4] at h ⊢;obtain ⟨⟨⟨e,a1⟩,hq⟩,a2⟩:=h
 have a0:q.Monic∧1 ≤ q.natDegree:=by rcases hq with ⟨h,d⟩|⟨h,d⟩<;>exact ⟨h,by omega⟩
 have h1:=Gd a0.1 (q:=1) (.inr (by simp;omega));exact ⟨⟨⟨e,a1⟩,by rcases hq with ⟨_,d⟩|⟨_,d⟩<;>[left;right]<;>exact ⟨h1.1,by omega⟩⟩,(N1 (m:=m) (s:=0) (by omega) e e a0.1 h1.1 (by omega) (by omega) h1.2.symm (λ _ _=>rfl)
  (λj hj=>by rw[T,coeff_one,In,B7])).mp a2⟩
lemma Rg {α:Type*} {f₁ f₂:α→ α} (b3:Ew f₁) (b2:Ew f₂)
 {m:ℕ} (Φ:P3→ α)
 (h1:∀ s∈O (m+2),Φ (N X s)=f₁ (Φ s)) (h2:∀ s∈O (m+2),Φ (N (X^2) s)=f₂ (Φ s))
 (p0 a0:E) (B:Finset Qn) (a8:B=univ.filter λb:Qn=>(p0,Qr a0 b)∈O (m+2))
 (hB:3 ≤ B.card) (a a' c c':G) (b b':Qn) (hb:b∈B) (hb':b'∈B):Φ (p0+C a,Qr a0 b+C c)=Φ (p0+C a',Qr a0 b'+C c'):=by
 have e1:∀ x y,x∈O (m+2)→ y∈O (m+2)→ N X x=N X y→ Φ x=Φ y:=λx y hx hy he=>b3 (by rw[←h1 x hx,←h1 y hy,he])
 have e2:∀ x y,x∈O (m+2)→ y∈O (m+2)→ N (X^2) x=N (X^2) y→ Φ x=Φ y:=λx y hx hy he=>b2 (by rw[←h2 x hx,←h2 y hy,he])
 let st:G→ Qn→ P3:=λx y=>(p0+C x,Qr a0 y)
 have a1:∀ x y,y∈B→ st x y∈O (m+2):=λx y hy=>by
  have a9:(p0,Qr a0 y)∈O (m+2):=by rw[a8] at hy;exact (Ep.mp hy).2
  rcases G1 x with rfl|rfl;· simpa[st] using a9
  simpa[st] using Re (by omega) a9
 have b1:∀ x y cv,y∈B→ Φ (p0+C x,Qr a0 y+C cv)=Φ (st x y):=λx y cv hy=>by
  rcases G1 cv with rfl|rfl;· simp[st]
  exact e1 _ _ (by simpa[st] using Rf (by omega) (a1 x y hy)) (a1 x y hy) (by rw[Ku,Ku];simp only[C9];rw[Qw])
 rw[b1 a b c hb,b1 a' b' c' hb']
 have b4:∀ x x' y y',y∈B→ y'∈B→ y.2=y'.2→ x+y.1=x'+y'.1→ Φ (st x y)=Φ (st x' y'):=λx x' y y' hy hy' a6 b5=>e1 _ _ (a1 x y hy) (a1 x' y' hy') (by
  rw[Ku,Ku];ext1
  · dsimp[st];rw[Qz,Qz,a6,Ba p0,Ba p0,show C x+(a0*X^2+C y'.2*X+C y.1)=a0*X^2+C y'.2*X+C (x+y.1) by simp[Ca];ring,show C x'+(a0*X^2+C y'.2*X+C y'.1)=a0*X^2+C y'.2*X+C (x'+y'.1) by simp[Ca];ring,b5]
  · exact (Qv p0 x 1 Hj).trans (Qv p0 x' 1 Hj).symm |> λh=>by simpa only [Cb] using h)
 have a2:∀ x x' y y',y∈B→ y'∈B→ x+y.2=x'+y'.2→ Φ (st x y)=Φ (st x' y'):=λx x' y y' hy hy' a6=>e2 _ _ (a1 x y hy) (a1 x' y' hy') (by
  rw[Kv,Kv];ext1
  · dsimp[st];rw[R3,R3,Ba p0,Ba p0,show C x+(a0*X+C y.2)=a0*X+C (x+y.2) by simp[Ca];ring,show C x'+(a0*X+C y'.2)=a0*X+C (x'+y'.2) by simp[Ca];ring,a6]
  · exact (Qv p0 x 2 (by omega)).trans (Qv p0 x' 2 (by omega)).symm)
 obtain ⟨⟨z1,z2⟩,hz⟩:∃ z:Qn,∀ w,w≠z→ w∈B:=by
  by_cases a7:B=univ;· exact ⟨(0,0),λ _ _=>a7▸Hm _⟩
  obtain ⟨z,hz⟩:∃ z:Qn,z∉B:=by by_contra hno;push Not at hno;exact a7 (eq_univ_of_forall hno)
  refine ⟨z,λw hw=>?_⟩;by_contra hnw
  have hc':=E3 (λt ht=>Cj.mpr ⟨λe=>hnw (e▸ht),Cj.mpr ⟨λe=>hz (e▸ht),Hm _⟩⟩:B ⊆ (univ.erase z).erase w);rw[Ch (Cj.mpr ⟨hw,Hm _⟩),Ch (Hm z)] at hc';simp at hc';omega
 let u:=(z1+1,z2);let v:=(z1,z2+1);let w:=(z1+1,z2+1)
 have a5:u∈B:=hz u λe=>Qt z1 (Ex e).1
 have a4:v∈B:=hz v λe=>Qt z2 (Ex e).2
 have a3:w∈B:=hz w λe=>Qt z1 (Ex e).1
 have e0:=a2 0 1 u w a5 a3 (by dsimp[u,w];rcases G1 z2 with rfl|rfl<;>decide);have e1':=a2 1 1 w v a3 a4 rfl;have e2':=b4 1 0 v w a4 a3 rfl (by dsimp[v,w];rw[Bu,E4]);have e3:=a2 0 1 w u a3 a5 (by dsimp[w,u];rw[Bu,E4]);have e4:=a2 0 0 w v a3 a4 rfl
 have b0:∀ x y,y∈B→ Φ (st x y)=Φ (st 0 u):=λx y hy=>by
  have hc':y=(z1,z2)∨y=u∨y=v∨y=w:=by
   rcases y with ⟨y1,y2⟩;rcases G1 (y1+z1) with h1'|h1'<;>rcases G1 (y2+z2) with h2'|h2'
   · left;exact H5 (Qs h1') (Qs h2')
   · right;right;left;exact H5 (Qs h1') (Qu h2')
   · right;left;exact H5 (Qu h1') (Qs h2')
   · right;right;right;exact H5 (Qu h1') (Qu h2')
  rcases hc' with rfl|rfl|rfl|rfl
  · rw[a2 x x (z1,z2) u hy a5 rfl];rcases G1 x with rfl|rfl<;>[rfl;exact (e0.trans e1' |>.trans e2' |>.trans e3).symm]
  · rcases G1 x with rfl|rfl<;>[rfl;exact (e0.trans e1' |>.trans e2' |>.trans e3).symm]
  · rcases G1 x with rfl|rfl<;>[exact e4.symm.trans (e2'.symm.trans (e0.trans e1').symm);exact (e0.trans e1').symm]
  · rcases G1 x with rfl|rfl<;>[exact e2'.symm.trans (e0.trans e1').symm;exact e0.symm]
 exact (b0 a b hb).trans (b0 a' b' hb').symm
lemma Rh {α:Type*} {f₁ f₂:α→ α} (d2:Ew f₁) (e0:Ew f₂)
 (Φ:P3→ α) (h1:∀ s∈O 1,Φ (N X s)=f₁ (Φ s)) (h2:∀ s∈O 1,Φ (N (X^2) s)=f₂ (Φ s))
 (s s':P3) (hs:s∈O 1) (hs':s'∈O 1) (hc:s.1.coeff 2=s'.1.coeff 2):Φ s=Φ s':=by
 have e:∀ p q:E,p∈mD 3→ q∈mD 2 ∪ mD 1→ (p,q)∈O 1:=λp q hp hq=>by
  simp only[O,Kq,Ep,Er];obtain ⟨c2,d1⟩:=(N4 3 p).mp hp;refine ⟨⟨hp,hq⟩,?_⟩
  rcases Es.mp hq with d4|d5<;>[obtain ⟨a7,b3⟩:=(N4 2 q).mp d4;obtain ⟨a7,b3⟩:=(N4 1 q).mp d5]<;>
   (rw[Kp];exact ⟨c2.ne_zero,a7.ne_zero,by first|(left;omega)|(right;omega),by rw[Ip];trivial⟩)
 have e1:∀ a b,a∈O 1→ b∈O 1→ N X a=N X b→ Φ a=Φ b:=λa b ha hb he=>d2 (by rw[←h1 a ha,←h1 b hb,he])
 have e2:∀ a b,a∈O 1→ b∈O 1→ N (X^2) a=N (X^2) b→ Φ a=Φ b:=λa b ha hb he=>e0 (by rw[←h2 a ha,←h2 b hb,he])
 have b6:∀ p q,(p,q)∈O 1→ Φ (p,q)=Φ (p,q+1):=λp q a8=>
  e1 _ _ a8 (Rf Hj a8) (by rw[Ku,Ku,Qw])
 have b9:∀ (c:G) (a:P3),a∈O 1→ a.1.coeff 2=c→ Φ a=Φ (X^3+C c*X^2,X):=λc ⟨p,q⟩ a8 hpc=>by
  simp only[O,Kq,Ep,Er,Es] at a8;obtain ⟨c2,d1⟩:=(N4 3 p).mp a8.1.1
  have a4:∀ a1 a0:G,X^3+C c*X^2+C a1*X+C a0∈mD 3:=λa1 a0=>(N4 3 _).mpr <| by
   simpa[Ba] using N6 (Bd 3) (B6 3)
    (Gl (Gl (Nj c ((Y 3 _).mpr (.inr (by simp)))) (Lp (R5 a1))) (Lp (Nh a0)))
  have b5:∀ b1 b0:G,X^2+C b1*X+C b0∈mD 2:=λb1 b0=>(N4 2 _).mpr <| by
   simpa[Ba] using N6 (Bd 2) (B6 2) (Nk b1 b0)
  have a9:X^2∈mD 2 ∪ mD 1:=Cl _ (by simpa using b5 0 0);have a3:X^2+X∈mD 2 ∪ mD 1:=Cl _ (by simpa using b5 1 0);have hX:X∈mD 2 ∪ mD 1:=mem_union_right _ ((N4 1 X).mpr ⟨Cd,Bq⟩)
  have b2:(X^2:E)/ₘX^2=1:=by simpa using J5 (1:E) 2
  have c8:(X^2+X:E)/ₘX^2=1:=by simpa using J6 (1:E) X ((Y 2 X).mpr (.inr (by simp)))
  have c6:(X:E)/ₘX^2=0:=by ext j;rw[J3,Eh,In,Cw]
  have d3:(X:E)/ₘX=1:=by simpa using Qx 1
  have c0:(X^2:E)/ₘX=X:=by rw[sq];exact Qx X
  have a6:(X^2+X:E)/ₘX=X+1:=by rw[show X^2+X=(X+1)*X by ring];exact Qx (X+1)
  have c4:∀ a1 a0 q',q'∈mD 2 ∪ mD 1→ Φ (X^3+C c*X^2+C a1*X+C a0,q')=Φ (X^3+C c*X^2+C a1*X,X):=λa1 a0 q' hq'=>by
   set P0:=X^3+C c*X^2+C a1*X
   have a2:P0∈mD 3:=by simpa[P0] using a4 a1 0
   have a5:P0+1∈mD 3:=by simpa[P0] using a4 a1 1
   have c5:(P0+1)/ₘX^2=P0/ₘX^2:=by simpa using Qv P0 1 2 (by omega)
   have b4:Φ (P0,X)=Φ (P0+1,X^2):=e2 _ _ (e _ _ a2 hX) (e _ _ a5 a9) (by simp only[Kv,c6,b2,c5,B7,G5]);have b7:Φ (P0+1,X^2)=Φ (P0,X^2+X):=e1 _ _ (e _ _ a5 a9) (e _ _ a2 a3) (by simp only[Ku,c0,a6,Qw];congr 1;ring);have c3:Φ (P0,X^2+X)=Φ (P0,X^2):=e2 _ _ (e _ _ a2 a3) (e _ _ a2 a9) (by simp only[Kv,c8,b2]);have e7:Φ (P0,X^2)=Φ (P0+1,X^2+X):=e1 _ _ (e _ _ a2 a9) (e _ _ a5 a3) (by simp only[Ku,c0,a6,Qw];congr 1;calc P0+X=P0+X+(1+1):=by rw[G3,B7]
    _=_:=by ring)
   have e6:Φ (P0,X^2)=Φ (P0+1,X):=e2 _ _ (e _ _ a2 a9) (e _ _ a5 hX) (by simp only[Kv,b2,c6,c5,B7])
   have b8:∀ P,P∈mD 3→ ∃ q1'∈({X^2,X^2+X,X}:Finset E),Φ (P,q')=Φ (P,q1'):=λP hP=>by
    rcases Es.mp hq' with h2'|h1'
    · obtain ⟨a7,b3⟩:=(N4 2 q').mp h2'
      have e3:q'.coeff 2=1:=by have h:=Cn a7;rwa[b3] at h
      have c1:q'=X^2+C (q'.coeff 1)*X+C (q'.coeff 0):=by
       ext j;rcases j with _|_|_|k
       · simp
       · simp
       · simp[e3]
       · rw[B1 (by omega:q'.natDegree < k+3)];simp
      rw[c1];rcases G1 (q'.coeff 1) with b1|b1<;>rcases G1 (q'.coeff 0) with b0|b0
      · exact ⟨X^2,by simp,by simp[b1,b0]⟩
      · exact ⟨X^2,by simp,by simp[b1,b0];exact (b6 _ _ (e _ _ hP a9)).symm⟩
      · exact ⟨X^2+X,by simp,by simp[b1,b0]⟩
      · exact ⟨X^2+X,by simp,by simp[b1,b0];exact (b6 _ _ (e _ _ hP a3)).symm⟩
    · obtain ⟨a7,b3⟩:=(N4 1 q').mp h1'
      have e4:q'.coeff 1=1:=by have h:=Cn a7;rwa[b3] at h
      have c1:q'=X+C (q'.coeff 0):=by
       ext j;rcases j with _|_|k
       · simp
       · simp[e4]
       · rw[B1 (by omega:q'.natDegree < k+2)];simp[coeff_X_of_ne_one (by omega:k+2≠1)]
      rw[c1];rcases G1 (q'.coeff 0) with b0|b0<;>[exact ⟨X,by simp,by simp[b0]⟩;exact ⟨X,by simp,by simp[b0];exact (b6 _ _ (e _ _ hP hX)).symm⟩]
   rcases G1 a0 with rfl|rfl
   · obtain ⟨q1',hq1',he⟩:=b8 P0 a2;simp only[Ck,Bl] at hq1';simpa[P0] using he.trans (by rcases hq1' with rfl|rfl|rfl<;>[exact (b4.trans b7 |>.trans c3).symm;exact (b4.trans b7).symm;rfl])
   · obtain ⟨q1',hq1',he⟩:=b8 (P0+1) a5;simp only[Ck,Bl] at hq1';simpa[P0] using he.trans (by rcases hq1' with rfl|rfl|rfl<;>[exact b4.symm;exact e7.symm.trans (b4.trans b7 |>.trans c3).symm;exact e6.symm.trans (b4.trans b7 |>.trans c3).symm])
  have e5:Φ (X^3+C c*X^2+X,X)=Φ (X^3+C c*X^2,X):=by
   have d9:X^3+C c*X^2∈mD 3:=by simpa using a4 0 0
   have d8:X^3+C c*X^2+X∈mD 3:=by simpa using a4 1 0
   have d7:X^3+C c*X^2+1∈mD 3:=by simpa using a4 0 1
   have c9:N X (X^3+C c*X^2,X)=(X^3+C c*X^2+1,X^2+C c*X):=by rw[Ku,d3];congr 1;rw[show X^3+C c*X^2=(X^2+C c*X)*X by ring];exact Qx _
   have c7:N X (X^3+C c*X^2+X,X^2+X)=(X^3+C c*X^2+1,X^2+C c*X+1):=by
    rw[Ku,a6];ext1
    · calc _=X^3+C c*X^2+1+(X+X):=by ring
      _=_:=by rw[G3,B7]
    · rw[show X^3+C c*X^2+X=(X^2+C c*X+1)*X by ring];exact Qx _
   have he:Φ (X^3+C c*X^2+X,X^2+X)=Φ (X^3+C c*X^2,X):=d2 (calc
    f₁ (Φ (X^3+C c*X^2+X,X^2+X))=Φ (N X (X^3+C c*X^2+X,X^2+X)):=(h1 _ (e _ _ d8 a3)).symm
    _=Φ (X^3+C c*X^2+1,X^2+C c*X+1):=by rw[c7]
    _=Φ (X^3+C c*X^2+1,X^2+C c*X):=(b6 _ _ (e _ _ d7 (Cl _ (by simpa using b5 c 0)))).symm
    _=Φ (N X (X^3+C c*X^2,X)):=by rw[c9]
    _=f₁ (Φ (X^3+C c*X^2,X)):=h1 _ (e _ _ d9 hX))
   exact (by simpa using (c4 1 0 (X^2+X) a3).symm:Φ (X^3+C c*X^2+X,X)=Φ (X^3+C c*X^2+X,X^2+X)).trans he
  have d6:p.coeff 3=1:=by have h:=Cn c2;rwa[d1] at h
  have d0:p=X^3+C c*X^2+C (p.coeff 1)*X+C (p.coeff 0):=by
   ext j;rcases j with _|_|_|_|k
   · simp
   · simp
   · simp[hpc]
   · simp[d6]
   · rw[B1 (by omega:p.natDegree < k+4)];simp
  rw[d0,c4 (p.coeff 1) (p.coeff 0) q (Es.mpr a8.1.2)]
  rcases G1 (p.coeff 1) with b1|b1<;>[simp[b1];simpa[b1] using e5]
 rw[b9 (s.1.coeff 2) s hs rfl,b9 (s.1.coeff 2) s' hs' hc.symm]
abbrev Rj (p q:E) (a:G) (b:Qn):P3:=(Qq p a,Qr (q/ₘX) b)
abbrev Rk (p q:E) (e h c:G) (b:Qn):P3:=(Qq p e+C h,Qr (q/ₘX) b+C c)
lemma Rm {α:Type*} {f₁ f₂:α→ α} (b6:Ew f₁) (c2:Ew f₂):∀ (m:ℕ),1 ≤ m→ ∀ (Φ:P3→ α),(∀ s∈O m,Φ (N X s)=f₁ (Φ s))→ (∀ s∈O m,Φ (N (X^2) s)=f₂ (Φ s))→∀ s s':P3,s∈O m→ s'∈O m→ s.1.coeff (2*m)=s'.1.coeff (2*m)→ Φ s=Φ s'
 | 0,hm,_,_,_,_,_,_,_,_=>by omega
 | 1,_,Φ,h1,h2,s,s',hs,hs',hc=>Rh b6 c2 Φ h1 h2 s s' hs hs' hc
 | m+2,_,Φ,h1,h2,s,s',hs,hs',hc=>by
  have a4:2 ≤ m+2:=by omega
  have a8:=Rg b6 c2 (m:=m) Φ h1 h2
  have b7:∀ p:E,p=Qq (p/ₘX^2) (p.coeff 1)+C (p.coeff 0):=λp=>by
   ext j;rcases j with _|_|k<;>simp[Qq,J1,J3]
  have a6:∀ q:E,q=Qr (q/ₘX^3) (q.coeff 1,q.coeff 2)+C (q.coeff 0):=λq=>by
   ext j;rcases j with _|_|_|k<;>simp[Qr,J1,J3]
  have c4:∀ (p':E) (x:G),p'∈mD (2*(m+1)+1)→ Qq p' x∈mD (2*(m+2)+1):=λp' x hp'=>by
   obtain ⟨hm',hd'⟩:=Md hp';exact Mm (N6 (hm'.mul (Bd 2)) (by rw[B8 hm'.ne_zero (Bj 2 Bn),hd',B6];omega) (Lp (R5 x)))
  have b4:∀ p' q' a1,(p',q')∈O (m+1)→ 3 ≤ (univ.filter λb:Qn=>Rj p' q' a1 b∈O (m+2)).card:=λp' q' a1 hs'=>Rd a4 hs' (c4 p' a1 (Er.mp (Ep.mp hs').1).1) (R4 p' a1)
  have c9:∀ p' q',(p',q')∈O (m+1)→ ∀ a1 a1' a0 a0' c c' (b b':Qn),Rj p' q' a1 b∈O (m+2)→ Rj p' q' a1' b'∈O (m+2)→Φ (Rk p' q' a1 a0 c b)=Φ (Rk p' q' a1' a0' c' b'):=by
   intro p' q' hs' a1 a1' a0 a0' c c' b b' hb hb'
   have b5:∀ x y0 y0' z0 z0' (b1 b2:Qn),Rj p' q' x b1∈O (m+2)→ Rj p' q' x b2∈O (m+2)→Φ (Rk p' q' x y0 z0 b1)=Φ (Rk p' q' x y0' z0' b2):=λx y0 y0' z0 z0' b1 b2 h1' h2'=>
    a8 _ _ _ rfl (b4 p' q' x hs') y0 y0' z0 z0' b1 b2 (Ep.mpr ⟨Hm _,h1'⟩) (Ep.mpr ⟨Hm _,h2'⟩)
   have d2:∀ y0 y0' z0 z0' (b0 b1:Qn),Rj p' q' 0 b0∈O (m+2)→ Rj p' q' 1 b1∈O (m+2)→Φ (Rk p' q' 0 y0 z0 b0)=Φ (Rk p' q' 1 y0' z0' b1):=λy0 y0' z0 z0' b0 b1 a5 e3=>by
    have d1:∀ x d:G,∃ u:Qn,u.2=d∧Rj p' q' x u∈O (m+2):=λx d=>by
     by_contra hno;push Not at hno
     have hc':(univ.filter λu:Qn=>Rj p' q' x u∈O (m+2)).card ≤ (univ.filter λu:Qn=>u.2≠d).card:=E3 λu hu=>Ep.mpr ⟨Hm _,λe=>hno u e (Ep.mp hu).2⟩
     have e5:=Cv (b4 p' q' x hs') hc';have e4:(univ.filter λu:Qn=>u.2≠d).card=2:=card_eq_two.mpr ⟨(0,d+1),(1,d+1),by simp,by
      ext ⟨u1,u2⟩;simp only[Ep,Hm,Hf,Ck,Bl,Prod.ext_iff];exact ⟨λd0=>by
       rcases G1 u1 with rfl|rfl<;>rcases G1 (u2+d) with h0|h1'
       · exact absurd (Qs h0) d0
       · exact .inl ⟨rfl,Qu h1'⟩
       · exact absurd (Qs h0) d0
       · exact .inr ⟨rfl,Qu h1'⟩,by rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) e<;>exact Qt d e⟩⟩
     omega
    obtain ⟨u0,d4,a9⟩:=d1 0 0;obtain ⟨u1,d3,c3⟩:=d1 1 1;rw[b5 0 y0 0 z0 0 b0 u0 a5 a9,b5 1 y0' 0 z0' 0 b1 u1 e3 c3]
    have c5:N X (Rk p' q' 0 0 0 u0)=(Qq (p'+q'/ₘX) 0+C u0.1,p'*X+C 0):=by
     rw[Ku];simp only[C8,B7,Qy,Qz,d4,Bm];ext1
     · dsimp[Qq];simp only[C8,Bm,B7];ring
     · simp
    have d5:N X (Rk p' q' 1 0 0 u1)=(Qq (p'+q'/ₘX) 0+C u1.1,p'*X+C 1):=by
     rw[Ku];simp only[C8,B7,Qy,Qz,d3,C9,C7];ext1
     · dsimp[Qq];simp only[C8,Bm,B7]
       have h':p'*X^2+C 1*X+(q'/ₘX*X^2+X+C u1.1)=(p'+q'/ₘX)*X^2+(X+X)+C u1.1:=by simp only[C9,C7];ring
       rw[h',G3,B7]
     · rfl
    have b3:(Qq (p'+q'/ₘX) 0+C u0.1,p'*X+C 0)∈O (m+2):=c5▸Qm (by omega) L1h (by simpa[Rk,Rj] using a9)
    have c6:(Qq (p'+q'/ₘX) 0+C u0.1)/ₘX^2=p'+q'/ₘX:=by dsimp[Qq];rw[Ba,show C 0*X+C u0.1=C u0.1 by simp];exact J6 _ _ (Lp (Nh _))
    have a7:(p'*X)/ₘX^2=p'/ₘX:=by rw[show p'*X=p'*X^1 by simp,show (X:E)^2=X^(1+1) by simp[sq],←J8,J5];simp
    have c0:=R8 a4 b3;rw[c6,show (p'*X+C 0)/ₘX^2=p'/ₘX by simpa using a7] at c0;let p0':=Qq (p'+q'/ₘX) 0;let qhi':=(p'/ₘX)/ₘX;have d9:p0'∈mD (2*(m+2)+1):=c4 _ 0 (Er.mp (Ep.mp c0).1).1;have e0:=Rd a4 c0 d9 (R4 _ 0)
    have b9:∀ x:G,p'*X+C x=Qr qhi' (p'.coeff 0,p'.coeff 1)+C x:=λx=>by
     rw[a6 (p'*X+C x)];simp only[Qr,T,coeff_C,Qv _ _ 3 (by omega),show (p'*X)/ₘX^3=(p'*X^1)/ₘX^(1+2) by simp,←J8,J5,show qhi'=p'/ₘX^2 by dsimp[qhi'];rw[show p'/ₘX/ₘX=(p'/ₘX^1)/ₘX^1 by simp,J8]];simp
    let a2:Qn:=(p'.coeff 0,p'.coeff 1)
    have e2:(p0',Qr qhi' a2)∈O (m+2):=by
     rw[show Qr qhi' a2=p'*X+C 0 by simpa using (b9 0).symm]
     rcases G1 u0.1 with hz|ho<;>[simpa[hz,p0'] using b3;simpa[ho,p0',G5] using Re (by omega) b3]
    exact b6 (by
     let B0:Finset Qn:=univ.filter λb=>(p0',Qr qhi' b)∈O (m+2)
     have b8:a2∈B0:=Ep.mpr ⟨Hm _,e2⟩;have hA:=a8 p0' qhi' B0 rfl e0 u0.1 u1.1 0 1 a2 a2 b8 b8
     have c8:Rk p' q' 0 0 0 u0∈O (m+2):=by simpa[Rk,Rj] using a9
     have c7:Rk p' q' 1 0 0 u1∈O (m+2):=by simpa[Rk,Rj] using c3
     calc f₁ (Φ (Rk p' q' 0 0 0 u0))=Φ (N X (Rk p' q' 0 0 0 u0)):=(h1 _ c8).symm
      _=Φ (p0'+C u0.1,Qr qhi' a2+C 0):=by rw[c5,b9 0]
      _=Φ (p0'+C u1.1,Qr qhi' a2+C 1):=hA
      _=Φ (N X (Rk p' q' 1 0 0 u1)):=by rw[d5,b9 1]
      _=f₁ (Φ (Rk p' q' 1 0 0 u1)):=h1 _ c7)
   rcases G1 a1 with rfl|rfl<;>rcases G1 a1' with rfl|rfl
   · exact b5 0 a0 a0' c c' b b' hb hb'
   · exact d2 a0 a0' c c' b b' hb hb'
   · exact (d2 a0' a0 c' c b' b hb' hb).symm
   · exact b5 1 a0 a0' c c' b b' hb hb'
  have a3:∀ s'∈O (m+1),(univ.filter λb:Qn=>Rj s'.1 s'.2 0 b∈O (m+2)).Nonempty:=λs' hs'=>card_pos.mp (Br (by norm_num:0 < 3) (b4 s'.1 s'.2 0 hs'))
  let Θ:P3→ α:=λs'=>if hs':s'∈O (m+1) then
   Φ (Rj s'.1 s'.2 0 (a3 s' hs').choose) else Φ s'
  have hΘ_p:∀ p q,(p,q)∈O (m+2)→ Φ (p,q)=Θ (p/ₘX^2,q/ₘX^2):=λp q c1=>by
   have hs':(p/ₘX^2,q/ₘX^2)∈O (m+1):=R8 a4 c1;simp only[Θ];rw[H6 hs'];set b0:=(a3 _ hs').choose;have a5:=(Ep.mp (a3 _ hs').choose_spec).2
   have a7:(q/ₘX^2)/ₘX=q/ₘX^3:=by rw[show q/ₘX^2/ₘX=(q/ₘX^2)/ₘX^1 by simp,J8]
   have e1:(Qq (p/ₘX^2) (p.coeff 1),Qr ((q/ₘX^2)/ₘX) (q.coeff 1,q.coeff 2))∈O (m+2):=by
    have d7:Qq (p/ₘX^2) (p.coeff 1)=p+C (p.coeff 0):=by
     have h:=Bp (·+C (p.coeff 0)) (b7 p);change p+C (p.coeff 0)=_ at h;rwa[Ba,G3,B7,eq_comm] at h
    have d6:Qr (q/ₘX^3) (q.coeff 1,q.coeff 2)=q+C (q.coeff 0):=by
     have h:=Bp (·+C (q.coeff 0)) (a6 q);change q+C (q.coeff 0)=_ at h;rwa[Ba,G3,B7,eq_comm] at h
    rw[a7,d7,d6]
    have hp':(p+C (p.coeff 0),q)∈O (m+2):=by rcases G1 (p.coeff 0) with h|h<;>[simpa[h] using c1;simpa[h] using Re (by omega) c1]
    rcases G1 (q.coeff 0) with h|h<;>[simpa[h] using hp';simpa[h] using Rf (by omega) hp']
   have hl:=c9 (p/ₘX^2) (q/ₘX^2) hs' (p.coeff 1) 0 (p.coeff 0) 0 (q.coeff 0) 0 (q.coeff 1,q.coeff 2) b0 e1 a5;simp only[Rk,Rj] at hl ⊢;rw[a7,←b7 p,←a6 q] at hl;rw[a7];simpa using hl
  have hΘs:∀ (q:E) (f:α→ α),q=X∨q=X^2→(∀ s∈O (m+2),Φ (N q s)=f (Φ s))→ ∀ s'∈O (m+1),Θ (N q s')=f (Θ s'):=λq f hq hf s' hs'=>by
   set b0:=(a3 s' hs').choose;have a5:=(Ep.mp (a3 s' hs').choose_spec).2;let p0:=Qq s'.1 0;let q0:=Qr (s'.2/ₘX) b0
   have d8:q∈letters1∨q∈letters2:=by rcases hq with rfl|rfl<;>[exact L1h;exact L2h]
   rw[show Θ s'=Φ (p0,q0) from H6 hs',←hf (p0,q0) a5,hΘ_p (N q (p0,q0)).1 (N q (p0,q0)).2 (Qm (by omega) d8 a5)]
   congr 1;rcases hq with rfl|rfl
   · rw[Ku,Ku];ext1
     · dsimp[p0,q0];rw[Qz];dsimp[Qq];simp only[C8,Bm,B7];rw[show s'.1*X^2+((s'.2/ₘX)*X^2+C b0.2*X+C b0.1)=(s'.1+s'.2/ₘX)*X^2+(C b0.2*X+C b0.1) by ring];exact (J6 _ _ (Nk _ _)).symm
     · dsimp[p0,q0];rw[Qy];simp only[C8,B7,show s'.1*X=s'.1*X^1 by simp,show (X:E)^2=X^(1+1) by simp[sq],←J8,J5];simp
   · rw[Kv,Kv];ext1
     · dsimp[p0,q0];rw[R3];dsimp[Qq];simp only[C8,Bm,B7];rw[J4,J5,Qv _ _ 2 (by omega),show ((s'.2/ₘX)*X)/ₘX^2=((s'.2/ₘX)*X^1)/ₘX^(1+1) by simp[sq],←J8,J5,show s'.2/ₘX=s'.2/ₘX^1 by simp,J8]
     · dsimp[p0,q0];rw[R4]
  rw[hΘ_p s.1 s.2 hs,hΘ_p s'.1 s'.2 hs'];exact Rm b6 c2 (m+1) (by omega) Θ (hΘs X f₁ (.inl rfl) h1) (hΘs (X^2) f₂ (.inr rfl) h2) _ _ (R8 a4 hs) (R8 a4 hs')
   (by simpa[J3,show 2*(m+1)+2=2*(m+2) by omega] using hc)
abbrev Pm (m:E):Type:={u:P3 // u∈PrimSet m}
abbrev Sm (M:ℕ):Type:={s:P3 // s∈O M}
abbrev Ω (m:E) (M:ℕ):Type:=Pm m×Sm M×Fin 2
abbrev Rn (n:ℕ):ℝ:=(2*Kd)^(-(n:ℤ))
abbrev Rp (m q:E) (u u' s s':P3):Prop:=primStep m q u=u'∧N q s=s'
lemma Rq {Γ:Type*} [Fintype Γ] [DecidableEq Γ] {P:Γ→ Γ→ ℝ}
 (hnn:∀ x y,0 ≤ P x y):∀ k x y,0 ≤ matPow P k x y
 | 0,x,y=>by simp only[matPow];split_ifs<;>norm_num
 | k+1,x,z=>C1 λy _=>Ef (Rq hnn k x y) (hnn y z)
lemma Rr {Γ:Type*} [Fintype Γ] [DecidableEq Γ] (P:Γ→ Γ→ ℝ):∀ a b x z,matPow P (a+b) x z=∑ y:Γ,matPow P a x y*matPow P b y z
 | a,0,x,z=>by simp[matPow]
 | a,b+1,x,z=>by
  rw[show a+(b+1)=(a+b)+1 by omega,matPow];simp_rw[Rr P a b x,E6,matPow,Bw]
  rw[By];exact Sc λ _ _=>Sc λ _ _=>C5 _ _ _
lemma Rs {Γ:Type*} [Fintype Γ] [DecidableEq Γ] {P:Γ→ Γ→ ℝ}
 (e:∀ x y,0 ≤ P x y) {a b:ℕ} {x y z:Γ}
 (ha:0 < matPow P a x y) (h:0 < matPow P b y z):0 < matPow P (a+b) x z:=by
 rw[Rr];exact Br (Eg ha h)
  (C3 (λw _=>Ef (Rq e a x w) (Rq e b w z)) (Hm y))
lemma Rt {Γ:Type*} [Fintype Γ] [DecidableEq Γ] (μ:Γ→ ℝ) (P:Γ→ Γ→ ℝ) (n:ℕ):matVec μ (matPow P (n+1))=matVec (matVec μ (matPow P n)) P:=by
 funext z;simp only[matVec,matPow,Bw,E6]
 rw[By];exact Sc λ _ _=>Sc λ _ _=>by ring
lemma Ru {R:Set ℕ} (h:∀ a b,a∈R→ b∈R→ a+b∈R)
 {b:ℕ} (hb:0 < b) (h1:b∈R) (h2:b+1∈R):∀ n ≥ b*b,n∈R:=by
 have e:∀ (k a:ℕ),0 < k→ a∈R→ k*a∈R:=λk a hk ha=>by
  induction k with
  | zero=>omega
  | succ k ih=>
   by_cases a3:k=0;· subst a3;simpa using ha
   rw[Nat.succ_mul];exact h _ _ (ih (by omega)) ha
 intro n hn;set q:=n / b;set r:=n % b;have hr:r < b:=Nat.mod_lt n hb
 have a0:q*b+r=n:=by rw[Bb];exact Nat.div_add_mod n b
 have hq:b ≤ q:=by nlinarith
 have a1:(q-r)*b+r*(b+1)=n:=by
  have:(q-r)*b+r*b+r=q*b+r:=by rw[←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  rw[H1,C6,←Ba,this,a0]
 rw[←a1];by_cases a2:r=0
 · rw[a2];simpa using e q b (by omega) h1
 · exact h _ _ (e (q-r) b (by omega) h1) (e r (b+1) (by omega) h2)
lemma Rv {Γ:Type} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]
  (P:Γ→ Γ→ ℝ) (a3:∀ x y,0 ≤ P x y)
  (e:∀ x y,∃ k:ℕ,0 < k∧0 < matPow P k x y)
  (c6:∀ d:ℕ,0 < d→ ∀ ψ:Γ→ ZMod d,(∀ x y,0 < P x y→ ψ y=ψ x+1)→ d=1):∃ K:ℕ,0 < K∧∀ x y,0 < matPow P K x y:=by
 let x0:Γ:=H2 Γ;let R:Set ℕ:={k|0 < k∧0 < matPow P k x0 x0}
 have a6:∀ a b,a∈R→ b∈R→ a+b∈R:=λa b ha hb=> ⟨Nat.add_pos_left ha.1 b,Rs a3 ha.2 hb.2⟩
 obtain ⟨r0,b3,a9⟩:=e x0 x0;have a0:r0∈R:=⟨b3,a9⟩;let g9:AddSubgroup ℤ:=AddSubgroup.closure ((λn:ℕ=>(n:ℤ)) '' R);obtain ⟨g,hg⟩:=Int.subgroup_cyclic g9
 have b4:g≠0:=λh0=>by
  rw[h0] at hg;have c2:(r0:ℤ)∈g9:=Ha ⟨r0,a0,rfl⟩;rw[hg] at c2
  have b8:(r0:ℤ)∈AddSubgroup.zmultiples (0:ℤ):=by rwa[AddSubgroup.zmultiples_eq_closure]
  rw[AddSubgroup.mem_zmultiples_iff] at b8;rcases b8 with ⟨k,hk⟩
  simp only[zsmul_zero] at hk;exact absurd (Nat.cast_eq_zero.mp hk.symm) (Nat.ne_of_gt a0.1)
 let d:ℕ:=g.natAbs;obtain ⟨sg,a4,a8⟩:∃ sg:ℤ,g=(d:ℤ)*sg∧sg*sg=1:=if h:0 ≤ g then ⟨1,by simp[d,Int.natAbs_of_nonneg h],rfl⟩ else ⟨-1,by simp only[d];omega,rfl⟩
 have a5:∀ z:ℤ,z∈g9↔(d:ℤ) ∣ z:=λz=>by
  rw[show z∈g9↔z∈AddSubgroup.zmultiples g by rw[hg,AddSubgroup.zmultiples_eq_closure],AddSubgroup.mem_zmultiples_iff];exact ⟨λ ⟨k,hk⟩=> ⟨k*sg,by rw[←hk,zsmul_eq_mul,a4];push_cast;ring⟩,λ ⟨k,hk⟩=> ⟨k*sg,by rw[hk,zsmul_eq_mul,a4];calc (k*sg)*((d:ℤ)*sg)=(d:ℤ)*k*(sg*sg):=by ring
     _=(d:ℤ)*k:=by rw[a8,C6]⟩⟩
 have b7:∀ x:Γ,∀ k1 k2:ℕ,0 < matPow P k1 x0 x→ 0 < matPow P k2 x0 x→ (k1:ZMod d)=(k2:ZMod d):=λx k1 k2 h1 h2=>by
  obtain ⟨r,hr,b9⟩:=e x x0
  have hd:(k1:ℤ)-(k2:ℤ)∈g9:=by
   have:=g9.sub_mem (Ha ⟨k1+r,⟨by omega,Rs a3 h1 b9⟩,rfl⟩)
    (Ha ⟨k2+r,⟨by omega,Rs a3 h2 b9⟩,rfl⟩)
   push_cast at this;simpa[sub_eq_add_neg,Ba] using this
  simpa[Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff_dvd_sub (k1:ℤ) (k2:ℤ) d).mpr (by simpa[neg_sub] using ((a5 _).mp hd).neg_right)
 have c4:d=1:=c6 d (Int.natAbs_pos.mpr b4) (λx=>((e x0 x).choose:ZMod d)) λx y c3=>by
  have:=b7 y (e x0 y).choose ((e x0 x).choose+1) (e x0 y).choose_spec.2
   (Rs a3 (e x0 x).choose_spec.2 (by simpa[matPow] using c3))
  simpa[Nat.cast_add] using this
 have c0:∀ a b:ℕ,(a=0∨a∈R)→ (b=0∨b∈R)→ a+b=0∨a+b∈R:=λa b ha hb=>by
  rcases ha with rfl|h1;· exact hb.imp (by simp) (by simp)
  rcases hb with rfl|h2;· exact .inr (by simpa using h1)
  exact .inr (a6 _ _ h1 h2)
 have b6:∀ z∈g9,∃ a b:ℕ,(a=0∨a∈R)∧(b=0∨b∈R)∧z=(a:ℤ)-(b:ℤ):=λz hz=>by
  induction hz using AddSubgroup.closure_induction with
  | mem _ hx=>rcases hx with ⟨n,hn,rfl⟩;exact ⟨n,0,.inr hn,.inl rfl,by simp⟩
  | zero=>exact ⟨0,0,.inl rfl,.inl rfl,by simp⟩
  | add _ _ _ _ ih1 ih2=>rcases ih1 with ⟨a1,b1,c8,a7,rfl⟩;rcases ih2 with ⟨a2,b2,c7,c5,rfl⟩;exact ⟨a1+a2,b1+b2,c0 _ _ c8 c7,c0 _ _ a7 c5,by push_cast;ring⟩
  | neg _ _ ih=>rcases ih with ⟨a,b,ha,hb,rfl⟩;exact ⟨b,a,hb,ha,by ring⟩
 obtain ⟨a,b,ha,hb,d1⟩:=b6 1 ((a5 1).mpr (by rw[c4];simp));let b0:=b+r0
 have c1:b0∈R:=by rcases hb with rfl|h<;>[simpa[b0] using a0;exact a6 b r0 h a0]
 have a7:b0+1∈R:=by rw[show b0+1=a+r0 by omega];rcases ha with rfl|h<;>[simpa using a0;exact a6 a r0 h a0]
 have b5:=Ru a6 (by have:=a0.1;omega:0 < b0) c1 a7
 let kx:Γ→ ℕ:=λx=>(e x x0).choose;let my:Γ→ ℕ:=λy=>(e x0 y).choose
 let K:=univ.sup kx+univ.sup my+b0*b0;refine ⟨K,by have h0:=c1.1;have:=Nat.mul_pos h0 h0;omega,λx y=>?_⟩;have d0:=le_sup (Hm x) (f:=kx);have c9:=le_sup (Hm y) (f:=my);have h4:=Rs a3 (Rs a3 (e x x0).choose_spec.2 (b5 (K-kx x-my y) (by omega)).2) (e x0 y).choose_spec.2;rwa[show kx x+(K-kx x-my y)+my y=K by omega] at h4
def Rw (m:E) (M:ℕ) (x y:Ω m M):ℝ:=match x.2.2,y.2.2 with
 | 0,0=>∑ q∈Hn,if Rp m q x.1.1 y.1.1 x.2.1.1 y.2.1.1 then (2*Kd)⁻¹ else 0
 | 0,1=>if y.1=x.1∧y.2.1=x.2.1 then (Kd^2)⁻¹ else 0
 | 1,0=>∑ q∈Hp,if Rp m q x.1.1 y.1.1 x.2.1.1 y.2.1.1 then (1 / 4:ℝ) else 0
 | 1,1=>0
def Rx (m:E) (M:ℕ) (x:Ω m M):ℝ:=if x.2.2=0 then Kk M x.2.1.1 else (Kd^2)⁻¹*Kk M x.2.1.1
lemma Ry (m:E) (M:ℕ) (x y:Ω m M):0 ≤ Rw m M x y:=by
 rcases x with ⟨_,_,h⟩;rcases y with ⟨_,_,e⟩
 have hp:=Ke;unfold Rw;fin_cases h<;>fin_cases e
 · exact C1 λ _ _=>by split_ifs<;>positivity
 · split_ifs<;>positivity
 · exact C1 λ _ _=>by split_ifs<;>positivity
 · norm_num
lemma Rz (m:E) (M:ℕ) (x:Ω m M):0 < Rx m M x:=by have e:0 < Kk M x.2.1.1:=(Ep.mp x.2.1.2).2;unfold Rx;split_ifs;exact e;exact Eg (inv_pos.mpr (pow_pos Ke 2)) e
lemma sum_Ω {m:E} {M:ℕ} (g:Ω m M→ ℝ):∑ x:Ω m M,g x=∑ u:Pm m,∑ s:Sm M,(g (u,s,0)+g (u,s,1)):=by rw[He];exact Sc λ _ _=>by rw[He];exact Sc λ _ _=>Fin.sum_univ_two _
lemma T0 {m:E} {M:ℕ} (hm:m.Monic) (hM:1 ≤ M) (x:Ω m M):∑ y:Ω m M,Rw m M x y=1:=by
 rcases x with ⟨u,s,b⟩;rw[sum_Ω]
 have a0:∀ (L:Finset E) (w:ℝ),(∀ q∈L,q∈Hn∨q∈Hp)→∑ u':Pm m,∑ s':Sm M,∑ q∈L,(if Rp m q u.1 u'.1 s.1 s'.1 then w else 0)=(L.card:ℝ)*w:=λL w hL=>by
  calc _=∑ u':Pm m,∑ q∈L,∑ s':Sm M,(if Rp m q u.1 u'.1 s.1 s'.1 then w else 0):=Sc λ _ _=>By
   _=∑ q∈L,∑ u':Pm m,∑ s':Sm M,(if Rp m q u.1 u'.1 s.1 s'.1 then w else 0):=By
   _=∑ _∈L,w:=Sc λq hq=>by
    let uq:Pm m:=⟨primStep m q u.1,K3 hm u.2⟩;let sq:Sm M:=⟨N q s.1,Qm hM (hL q hq) s.2⟩;rw[Bx uq]
    · rw[Bx sq]
      · simp[Rp,uq,sq]
      · intro s' _ hs';simp[Rp,show N q s.1≠s'.1 from λe=>hs' (Ez e.symm)]
      · exact Au
    · intro u' _ hu';exact Bv λ _ _=>J λh=>hu' (Ez h.1.symm)
    · exact Au
   _=_:=by rw[Bz,C0]
 fin_cases b
 · simp_rw[Cm];change (∑ u',∑ s',∑ q∈Hn,_)+(∑ u',∑ s',if u'=u∧s'=s then (Kd^2)⁻¹ else 0)=1;rw[a0 letters1 _ (λ _ h=>.inl h),Jq,show ∑ u':Pm m,∑ s':Sm M,(if u'=u∧s'=s then (Kd^2)⁻¹ else 0)=(Kd^2)⁻¹ by
   rw[Bx u]
   · rw[Bx s]<;>simp+contextual
   · intro _ _ hu';exact Bv λ _ _=>J λh=>hu' h.1
   · exact Au]
   have a2:=Kf;have a1:=Kg;field_simp [a2];push_cast;linarith [a1]
 · simp only[Rw,B7];rw[a0 letters2 _ (λ _ h=>.inr h),Jr];norm_num
lemma T1 {m:E} {M:ℕ} (hm:m.Monic) (hM:1 ≤ M):matVec (Rx m M) (Rw m M)=Rx m M:=by
 funext ⟨u',s',b'⟩;unfold matVec;rw[sum_Ω]
 have e:∀ (L:Finset E) (c w:ℝ),∑ u:Pm m,∑ s:Sm M,(c*Kk M s.1)*(∑ q∈L,if Rp m q u.1 u'.1 s.1 s'.1 then w else 0)=(c*w)*∑ q∈L,∑ s∈Kq M,if N q s=s'.1 then Kk M s else 0:=λL c w=>by
  have a0:∀ q:E,∑ u:Pm m,∑ s:Sm M,(if Rp m q u.1 u'.1 s.1 s'.1 then (c*w)*Kk M s.1 else 0)=(c*w)*∑ s∈Kq M,if N q s=s'.1 then Kk M s else 0:=λq=>by
   let ui:Pm m:=⟨K4 m q u'.1,K5 hm u'.2⟩;rw[Bx ui]
   · simp only[Rp,ui,K6 hm u'.2,Hf];rw[Bw,show (∑ s:Sm M,if N q s.1=s'.1 then (c*w)*Kk M s.1 else 0)=∑ s∈O M,if N q s=s'.1 then (c*w)*Kk M s else 0 from Ed (O M) (λs=>if N q s=s'.1 then (c*w)*Kk M s else 0)];rw[show (∑ s∈O M,if N q s=s'.1 then (c*w)*Kk M s else 0)=∑ s∈Kq M,if N q s=s'.1 then (c*w)*Kk M s else 0 from C2 (Cy _ _) λs hs hn=>by
      split_ifs
      · exact mul_eq_zero_of_right (c*w) (Cu (not_lt.mp λhp=>hn (Ep.mpr ⟨hs,hp⟩)) (Km M 0 s.1 s.2))
      · rfl]
     exact Sc λ _ _=>by split_ifs<;>ring
   · intro u _ hu;exact Bv λ _ _=>J λh=>hu (Ez (by dsimp[ui];rw[←h.1,K7 hm u.2]))
   · exact Au
  calc _=∑ u:Pm m,∑ q∈L,∑ s:Sm M,(if Rp m q u.1 u'.1 s.1 s'.1 then (c*w)*Kk M s.1 else 0):=
        Sc λ _ _=>by simp_rw[Bw];rw[By];exact Sc λ _ _=>Sc λ _ _=>by split_ifs<;>ring
   _=∑ q∈L,∑ u:Pm m,∑ s:Sm M,(if Rp m q u.1 u'.1 s.1 s'.1 then (c*w)*Kk M s.1 else 0):=By
   _=∑ q∈L,(c*w)*∑ s∈Kq M,if N q s=s'.1 then Kk M s else 0:=Sc λq _=>a0 q
   _=_:=(Bw _ _ _).symm
 fin_cases b'
 · simp only[Rx,↓reduceIte,H9,Rw,show ¬(2:ℕ)=1 by decide];rw[Sc λ _ _=>Cm,Cm];have h1:=e Hn 1 (2*Kd)⁻¹;have h2:=e Hp (Kd^2)⁻¹ (1 / 4:ℝ);simp only[C7] at h1;rw[show (Kd^2)⁻¹*(1 / 4:ℝ)=((2*Kd)^2)⁻¹ by ring] at h2;rw[h1,h2];exact Ql hM (Ep.mp s'.2).1
 · simp only[Rx,H9,↓reduceIte,Rw,Bg,B7];rw[Bx u']
   · rw[Bx s']
     · simp[Bb]
     · intro _ _ hs;simp[hs.symm]
     · exact Au
   · intro _ _ hu;exact Bv λ _ _=>by simp[hu.symm]
   · exact Au
lemma Ω_ne {m:E} {M:ℕ} (h:m.Monic) (hM:1 ≤ M):Nonempty (Ω m M):=by obtain ⟨w,e⟩:=card_pos.mp (by rw[Jy];exact Jz (2*M+1));exact ⟨⟨⟨u0 m,K2 h⟩,⟨Kt (2*M+1) (2*M+1) (aux w),N3 hM Hj e⟩,0⟩⟩
lemma T2 {m q:E} {M:ℕ} (hm:m.Monic) (hM:1 ≤ M) (e:q∈letters1) (u:Pm m) (s:Sm M):0 < Rw m M (u,s,0) (⟨primStep m q u.1,K3 hm u.2⟩,⟨N q s.1,Qm hM (.inl e) s.2⟩,0):=by
 have h:=C3 (s:=Hn) (f:=λq'=>if Rp m q' u.1 (primStep m q u.1) s.1 (N q s.1) then (2*Kd)⁻¹ else 0)
  (λ _ _=>by have:=Ke;split_ifs<;>positivity) e
 exact Br (show (0:ℝ) < (2*Kd)⁻¹ by have:=Ke;positivity) (by simpa[Rw,Rp] using h)
lemma T3 {m:E} {M:ℕ} (u:Pm m) (s:Sm M):0 < Rw m M (u,s,0) (u,s,1):=by unfold Rw;dsimp;simp;have:=Ke;positivity
lemma T4 {m q:E} {M:ℕ} (hm:m.Monic) (hM:1 ≤ M) (e:q∈letters2) (u:Pm m) (s:Sm M):0 < Rw m M (u,s,1) (⟨primStep m q u.1,K3 hm u.2⟩,⟨N q s.1,Qm hM (.inr e) s.2⟩,0):=by
 have h:=C3 (s:=Hp) (f:=λq'=>if Rp m q' u.1 (primStep m q u.1) s.1 (N q s.1) then (1 / 4:ℝ) else 0)
  (λ _ _=>by split_ifs<;>norm_num) e
 exact Br (by norm_num:(0:ℝ) < 1 / 4) (by simpa[Rw,Rp] using h)
lemma T5 {M:ℕ} {s:P3} (hs:s∈O M):(N (X+1) s).1.coeff (2*M)=(N X s).1.coeff (2*M)+1:=by obtain ⟨e,h⟩:=Md (Er.mp (Ep.mp hs).1).1;have hd:(X+1:E).natDegree=1:=(Gd Cd (.inr (by simp:(1:E).natDegree < X.natDegree))).2.trans Bq;rw[N,hd,Cb,N,Bq,Cb,show (X+1)*s.1+s.2=(X*s.1+s.2)+s.1 by ring,show ((X*s.1+s.2)+s.1)/ₘX=((X*s.1+s.2)+s.1)/ₘX^1 by simp,show (X*s.1+s.2)/ₘX=(X*s.1+s.2)/ₘX^1 by simp,J4,T,J3 s.1 1 (2*M),show 2*M+1=s.1.natDegree from h.symm,Cn e]
lemma T6 {M:ℕ} {s:P3} (e:s∈O M):(N (X^2+1) s).1.coeff (2*M)=(N (X^2) s).1.coeff (2*M):=by obtain ⟨_,a0⟩:=Md (Er.mp (Ep.mp e).1).1;have h:(X^2+1:E).natDegree=2:=(Gd (Bd 2) (.inr (by simp:(1:E).natDegree < (X^2:E).natDegree))).2.trans (B6 2);rw[N,h,N,B6,show (X^2+1)*s.1+s.2=(X^2*s.1+s.2)+s.1 by ring,J4,T,J3 s.1 2 (2*M),B1 (by omega:s.1.natDegree < 2*M+2),B7]
lemma T7 {m q:E} (e:m.Monic) {u:P3} (h:u∈PrimSet m):primStep m (q+1) u=K8 m (primStep m q u):=by have hu':=(Er.mp (Ep.mp h).1).1;simp only[primStep,K8];exact H5 (by rw[H0,C7,show q*u.1+u.1+u.2=(q*u.1+u.2)+u.1 by ring,J0 _ _ m e,Gw e hu',J0 _ _ m e,Gw e hu']) rfl
lemma T8 {m:E} {M:ℕ} (b8:Sec3Props) (hm:m.Monic) (hM:1 ≤ M):∀ x y:Ω m M,∃ k:ℕ,0 < k∧0 < matPow (Rw m M) k x y:=by
 intro x y
 let e:Finset (Ω m M):=univ.filter λz=>∃ k:ℕ,0 < k∧0 < matPow (Rw m M) k x z
 suffices hCall:e=univ from (Ep.mp (show y∈e by rw[hCall];exact Hm y)).2
 have a3:∀ a b,a∈e→ 0 < Rw m M a b→ b∈e:=λa b ha hP=>by
  obtain ⟨k,_,d5⟩:=(Ep.mp ha).2;exact Ep.mpr ⟨Hm b,k+1,by omega,Rs (Ry m M) d5 (by simpa[matPow] using hP)⟩
 have c9:e.Nonempty:=by
  by_contra hemp;rw[not_nonempty_iff_eq_empty] at hemp
  have h1:=Bv (s:=(univ:Finset (Ω m M))) λz _=>Cu (not_lt.mp λhp=>by
   have:z∈e:=Ep.mpr ⟨Hm z,1,Nat.one_pos,by simpa[matPow] using hp⟩;simp[hemp] at this) (Ry m M x z)
  linarith [T0 hm hM x]
 have b0:∀ a b,b∈e→ 0 < Rw m M a b→ a∈e:=λa b hb hP=>by
  by_contra ha;have d3:=T1 hm hM
  have d0:∑ z∈e,Rx m M z=∑ w:Ω m M,Rx m M w*∑ z∈e,Rw m M w z:=by
   calc _=∑ z∈e,∑ w:Ω m M,Rx m M w*Rw m M w z:=Sc λz _=>(E5 d3 z).symm
    _=_:=by rw[By];exact Sc λ _ _=>(Bw _ _ _).symm
  have d9:∑ w∈e,Rx m M w*∑ z∈e,Rw m M w z=∑ w∈e,Rx m M w:=Sc λw hw=>by
   rw[C2 (subset_univ e) λz _ hz=>Cu (not_lt.mp λhp=>hz (a3 w z hw hp)) (Ry m M w z),T0 hm hM w,C6]
  have d7:=(sum_add_sum_compl e λw=>Rx m M w*∑ z∈e,Rw m M w z).symm;have d8:=Eg (Rz m M a) (Br hP (C3 (λz _=>Ry m M a z) hb));have e0:=C3 (f:=λw=>Rx m M w*∑ z∈e,Rw m M w z) (λw _=>Ef (le_of_lt (Rz m M w)) (C1 λz _=>Ry m M w z)) (mem_compl.mpr ha);linarith
 let a0:E→ Pm m→ Pm m:=λq u=> ⟨primStep m q u.1,K3 hm u.2⟩
 let a2:Pm m→ Pm m:=λu=> ⟨K8 m u.1,K9 hm u.2⟩
 have b1:∀ q,Ew (a0 q):=λq u1 u2 he=>Ez <| by
  have:=Bp (λv=>K4 m q v.1) he;simpa[a0,K7 hm u1.2,K7 hm u2.2] using this
 have a4:∀ f:Pm m→ Pm m,Ew f→ Ew (λF:Finset (Pm m)=>F.image f):=λf hf F1 F2 he=>by
  ext u;constructor<;>intro hu
  · obtain ⟨v,hv,b4⟩:=Bs.mp (by dsimp only at he;rw[←he];exact Ee f hu);exact hf b4▸hv
  · obtain ⟨v,hv,b4⟩:=Bs.mp (by dsimp only at he;rw[he];exact Ee f hu);exact hf b4▸hv
 let Φ:P3→ Finset (Pm m):=λs=>if h:s∈O M then univ.filter λu=>(u,⟨s,h⟩,0)∈e else ∅
 have hΦs:∀ q,q∈Hn∨q∈Hp→ ∀ s∈O M,Φ (N q s)=(Φ s).image (a0 q):=λq hq s hs=>by
  have a5:=Qm hM hq hs
  have b6:∀ u:Pm m,(u,⟨s,hs⟩,0)∈e↔(a0 q u,⟨N q s,a5⟩,0)∈e:=λu=>by
   rcases hq with h1|h2
   · have he:=T2 hm hM h1 u ⟨s,hs⟩;exact ⟨λh=>a3 _ _ h he,λh=>b0 _ _ h he⟩
   · have c3:=T3 u ⟨s,hs⟩;have c2:=T4 hm hM h2 u ⟨s,hs⟩;exact ⟨λh=>a3 _ _ (a3 _ _ h c3) c2,λh=>b0 _ _ (b0 _ _ h c2) c3⟩
  ext v;simp only[Φ,H6 hs,H6 a5,Ep,Bs,Hm,Hf];exact ⟨λhv=>let u:Pm m:=⟨K4 m q v.1,K5 hm v.2⟩
   let c1:a0 q u=v:=Ez (K6 hm v.2)
   ⟨u,(b6 u).mpr (c1.symm▸hv),c1⟩,λ ⟨u,hu,he⟩=>he▸(b6 u).mp hu⟩
 have b7:=Rm (a4 _ (b1 X)) (a4 _ (b1 (X^2))) M hM Φ (hΦs X L1h) (hΦs (X^2) L2h)
 let g:G→ Finset (Pm m):=λc=>if h:∃ s∈O M,s.1.coeff (2*M)=c then Φ h.choose else ∅
 have a6:∀ s∈O M,Φ s=g (s.1.coeff (2*M)):=λs hs=>by
  have hx:∃ s'∈O M,s'.1.coeff (2*M)=s.1.coeff (2*M):=⟨s,hs,rfl⟩;simp only[g,H6 hx];exact b7 s hx.choose hs hx.choose_spec.1 hx.choose_spec.2.symm
 have a1:∀ q,q∈Hn∨q∈Hp→ ∀ s∈O M,g ((N q s).1.coeff (2*M))=(g (s.1.coeff (2*M))).image (a0 q):=λq hq s hs=>by rw[←a6 _ (Qm hM hq hs),←a6 s hs,hΦs q hq s hs]
 have b2:Ew a2:=λu1 u2 he=>Ez <| by
  have:=Bp (λv:Pm m=>K8 m v.1) he;simpa[a2,Ka hm u1.2,Ka hm u2.2] using this
 have ⟨⟨_,s0,_⟩⟩:=Ω_ne hm hM
 have c6:g 0=g 1:=by
  have hσ:=a4 _ b2
  have b5:∀ (q:E) (F:Finset (Pm m)),F.image (a0 (q+1))=(F.image (a0 q)).image a2:=λq F=>by
   ext v;simp only[Bs];exact ⟨λ ⟨u,hu,he⟩=> ⟨a0 q u,⟨u,hu,rfl⟩,by rw[←he];exact Ez (T7 hm u.2).symm⟩,λ ⟨_,⟨u,hu,rfl⟩,he⟩=> ⟨u,hu,by rw[←he];exact Ez (T7 hm u.2)⟩⟩
  have a9:g ((N X s0.1).1.coeff (2*M)+1)=(g ((N X s0.1).1.coeff (2*M))).image a2:=by rw[←T5 s0.2,a1 (X+1) L1h s0.1 s0.2,b5,←a1 X L1h s0.1 s0.2]
  have a8:g ((N (X^2) s0.1).1.coeff (2*M))=(g ((N (X^2) s0.1).1.coeff (2*M))).image a2:=by conv_lhs=>rw[←T6 s0.2,a1 (X^2+1) L2h s0.1 s0.2,b5,←a1 (X^2) L2h s0.1 s0.2]
  rcases G1 ((N X s0.1).1.coeff (2*M)) with c5|c5<;>rcases G1 ((N (X^2) s0.1).1.coeff (2*M)) with c4|c4<;>
   simp only[c5,c4,Bu,G2] at a9 a8
  · exact a8.trans a9.symm
  · exact hσ (a9.symm.trans a8)
  · exact (hσ (a9.symm.trans a8)).symm
  · exact a9.trans a8.symm
 have a7:∀ c,g c=g 0:=λc=>by rcases G1 c with rfl|rfl;rfl;exact c6.symm
 have c7:(g 0).Nonempty:=by
  obtain ⟨⟨u,s,b⟩,hz⟩:=c9;fin_cases b
  · exact ⟨u,by rw[←a7 (s.1.1.coeff (2*M)),←a6 s.1 s.2];simpa[Φ,H6 s.2] using hz⟩
  · have hq:(X^2:E)∈letters2:=by simp[letters2]
    have a5:=Qm hM (.inr hq) s.2;exact ⟨a0 (X^2) u,by rw[←a7 ((N (X^2) s.1).1.coeff (2*M)),←a6 _ a5];simpa[Φ,H6 a5] using a3 _ _ hz (T4 hm hM hq u s)⟩
 have c8:∀ q,q.natDegree=1∨q.natDegree=2→ ∀ u:Pm m,u∈g 0→ a0 q u∈g 0:=λq d4 u hu=>by
  have:=a1 q (Jt d4) s0.1 s0.2;rw[a7 ((N q s0.1).1.coeff (2*M)),a7 (s0.1.1.coeff (2*M))] at this;rw[this];exact Ee _ hu
 have b3:∀ w:List E,∀ u:P3,u∈PrimSet m→ primWalk m w u∈PrimSet m:=λw=>by
  induction w with|nil=>exact λ _ h=>h|cons q l ih=>exact λu h=>K3 hm (ih u h)
 have d6:∀ w:List E,(∀ q∈w,q.natDegree=1∨q.natDegree=2)→ ∀ u:Pm m,u∈g 0→ (⟨primWalk m w u.1,b3 w u.1 u.2⟩:Pm m)∈g 0:=by
  intro w hw u hu;induction w with
  | nil=>simpa[primWalk] using hu
  | cons q l ih=>exact c8 q (hw q (List.mem_cons.mpr (.inl rfl))) ⟨primWalk m l u.1,b3 l u.1 u.2⟩ (ih λq' h=>hw q' (List.mem_cons.mpr (.inr h)))
 have b9:g 0=univ:=by
  obtain ⟨ui,d2⟩:=c7;ext v;simp only[Hm,iff_true];obtain ⟨w,hw,d1⟩:=b8.2.1 m hm ui.1 ui.2 v.1 v.2;have:=d6 w hw ui d2;rwa[show (⟨primWalk m w ui.1,b3 w ui.1 ui.2⟩:Pm m)=v from Ez d1] at this
 ext ⟨zu,zs,zb⟩;simp only[Hm,iff_true]
 have c0:(zu,zs,0)∈e:=by
  have:zu∈Φ zs.1:=by rw[a6 zs.1 zs.2,a7,b9];exact Hm _
  simpa[Φ,H6 zs.2] using this
 fin_cases zb;exact c0;exact a3 _ _ c0 (T3 zu zs)
lemma T9 {m:E} {M:ℕ} (a8:Sec3Props) (hm:m.Monic) (hM:1 ≤ M):∀ d:ℕ,0 < d→ ∀ ψ:Ω m M→ ZMod d,(∀ x y,0 < Rw m M x y→ ψ y=ψ x+1)→ d=1:=by
 intro d hd ψ hψ
 let a1:E→ Pm m→ Pm m:=λq u=> ⟨primStep m q u.1,K3 hm u.2⟩
 let e:E→ Pm m→ Pm m:=λq u=> ⟨K4 m q u.1,K5 hm u.2⟩
 let a0:Pm m→ Pm m:=λu=> ⟨K8 m u.1,K9 hm u.2⟩
 let Φ:P3→ (Pm m→ ZMod d):=λs u=>if h:s∈O M then ψ (u,⟨s,h⟩,0) else 0
 have hΦs:∀ q,q∈Hn∨q∈Hp→ ∀ s∈O M,Φ (N q s)=λu=>Φ s (e q u)+(q.natDegree:ZMod d):=λq hq s hs=>by
  funext u;have a9:=Qm hM hq hs;simp only[Φ,H6 hs,H6 a9];have b1:a1 q (e q u)=u:=Ez (K6 hm u.2)
  rcases hq with h1|h2
  · rw[((Jn q).mp h1).2];simpa[a1,b1] using hψ _ _ (T2 hm hM h1 (e q u) ⟨s,hs⟩)
  · rw[((Jp q).mp h2).2];push_cast;rw[show (2:ZMod d)=1+1 by norm_num]
    have c0:ψ (u,⟨N q s,a9⟩,0)=ψ (e q u,⟨s,hs⟩,1)+1:=by convert hψ _ _ (T4 hm hM h2 (e q u) ⟨s,hs⟩) using 2;exact H5 b1.symm rfl
    rw[c0,hψ _ _ (T3 (e q u) ⟨s,hs⟩),Ba]
 have a6:∀ (q:E) (k:ZMod d),Ew (λ (f:Pm m→ ZMod d) (u:Pm m)=>f (e q u)+k):=λq k f1 f2 he=>by
  funext u;have:=E5 he (a1 q u);dsimp only at this;rwa[show e q (a1 q u)=u from Ez (K7 hm u.2),add_right_cancel_iff] at this
 have a7:=Rm (a6 X 1) (a6 (X^2) 2) M hM Φ
  (λs hs=>by have:=hΦs X L1h s hs;simpa[Bq] using this)
  (λs hs=>by have:=hΦs (X^2) L2h s hs;rw[B6] at this;simpa using this)
 let g:G→ (Pm m→ ZMod d):=λc=>if h:∃ s∈O M,s.1.coeff (2*M)=c then Φ h.choose else 0
 have a2:∀ s∈O M,Φ s=g (s.1.coeff (2*M)):=λs hs=>by
  have hx:∃ s'∈O M,s'.1.coeff (2*M)=s.1.coeff (2*M):=⟨s,hs,rfl⟩;simp only[g,H6 hx];exact a7 s hx.choose hs hx.choose_spec.1 hx.choose_spec.2.symm
 have a3:∀ q (u:Pm m),e (q+1) u=e q (a0 u):=λq u=>Ez <| by
  have he:=T7 hm (e (q+1) u).2 (q:=q);rw[show primStep m (q+1) (e (q+1) u).1=u.1 from K6 hm u.2] at he;have h1:=Bp (K8 m) he;rw[Ka hm (K3 hm (e (q+1) u).2)] at h1;have h2:=Bp (K4 m q) h1;rw[K7 hm (e (q+1) u).2] at h2;exact h2.symm
 have ⟨⟨_,s0,_⟩⟩:=Ω_ne hm hM
 have b9:g 0=g 1:=by
  have h1:=hΦs X L1h s0.1 s0.2;have b8:=hΦs (X+1) L1h s0.1 s0.2;have h2:=hΦs (X^2) L2h s0.1 s0.2;have b7:=hΦs (X^2+1) L2h s0.1 s0.2;rw[a2 _ (Qm hM L1h s0.2),a2 s0.1 s0.2] at h1 b8;rw[a2 _ (Qm hM L2h s0.2),a2 s0.1 s0.2] at h2 b7;have c3:(X+1:E).natDegree=X.natDegree:=(Gd Cd (.inr (by simp:(1:E).natDegree < X.natDegree))).2;have c2:(X^2+1:E).natDegree=(X^2:E).natDegree:=(Gd (Bd 2) (.inr (by simp:(1:E).natDegree < (X^2:E).natDegree))).2
  have a5:∀ u:Pm m,g ((N X s0.1).1.coeff (2*M)+1) u=g ((N X s0.1).1.coeff (2*M)) (a0 u):=λu=>by
   have b4:=E5 b8 u;rw[T5 s0.2] at b4;rw[b4,c3,a3 X,←E5 h1 (a0 u)]
  have a4:∀ u:Pm m,g ((N (X^2) s0.1).1.coeff (2*M)) u=g ((N (X^2) s0.1).1.coeff (2*M)) (a0 u):=λu=>by
   have b3:=E5 b7 u;rw[T6 s0.2] at b3;rw[b3,c2,a3 (X^2),←E5 h2 (a0 u)]
  funext u
  rcases G1 ((N X s0.1).1.coeff (2*M)) with b6|b6<;>rcases G1 ((N (X^2) s0.1).1.coeff (2*M)) with b5|b5<;>
   simp only[b6,b5,Bu,G2] at a5 a4
  · exact (a4 u).trans (a5 u).symm
  · have:=a5 (a0 u);rw[show a0 (a0 u)=u from Ez (Ka hm u.2)] at this;exact this.symm.trans (a4 u).symm
  · have:=a5 (a0 u);rw[show a0 (a0 u)=u from Ez (Ka hm u.2)] at this;exact (a4 u).trans this
  · exact (a5 u).trans (a4 u).symm
 have b2:∀ c,g c=g 0:=λc=>by rcases G1 c with rfl|rfl;rfl;exact b9.symm
 refine a8.2.2.1 m hm d (λu=>if hu:u∈PrimSet m then g 0 ⟨u,hu⟩ else 0) hd λu hu q c1=>?_
 have b0:=Jt c1;have:=E5 (hΦs q b0 s0.1 s0.2) (a1 q ⟨u,hu⟩);rw[a2 _ (Qm hM b0 s0.2),a2 s0.1 s0.2,b2 ((N q s0.1).1.coeff (2*M)),b2 (s0.1.1.coeff (2*M)),show e q (a1 q ⟨u,hu⟩)=⟨u,hu⟩ from Ez (K7 hm hu)] at this;dsimp only[a1] at this;simpa[hu,K3 hm hu] using this
lemma Ta {Γ:Type} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] (P:Γ→ Γ→ ℝ)
 (hK:∃ K:ℕ,0 < K∧∀ x y,0 < matPow P K x y):∃ (K:ℕ) (δ:ℝ) (ν:Γ→ ℝ),0 < K∧0 < δ∧δ ≤ 1∧(∀ y,0 ≤ ν y)∧(∑ y,ν y=1)∧(∀ x y,δ*ν y ≤ matPow P K x y):=by
 obtain ⟨K,a2,a3⟩:=hK;let a0:Finset ℝ:=univ.image (λp:Γ×Γ=>matPow P K p.1 p.2);have a1:a0.Nonempty:=⟨_,Bs.mpr ⟨(H2 Γ,H2 Γ),Hm _,rfl⟩⟩;let e:ℝ:=a0.min' a1
 have a4:0 < e:=by rcases Bs.mp (min'_mem a0 a1) with ⟨⟨x,y⟩,_,he⟩;dsimp only[e];rw[←he];exact a3 x y
 let h:ℝ:=Fintype.card Γ;have hN:0 < h:=Nat.cast_pos.mpr Fintype.card_pos;refine ⟨K,min 1 (h*e),λ _=>h⁻¹,a2,lt_min zero_lt_one (Eg hN a4),min_le_left _ _,λ _=>inv_nonneg.mpr hN.le,by simp[h,hN.ne'],λx y=>Cv (by
  have:=mul_le_mul_of_nonneg_right (min_le_right 1 (h*e)) (inv_nonneg.mpr hN.le);rwa[show h*e*h⁻¹=e by field_simp [hN.ne']] at this) (min'_le a0 _ (Bs.mpr ⟨(x,y),Hm _,rfl⟩))⟩
lemma Tb {m:E} (hm:m.Monic):∀ (w:List E) {u:P3},u∈PrimSet m→ primWalk m w u∈PrimSet m
 | [],_,hu=>hu|q::l,_,hu=>by rw[primWalk.eq_def];exact K3 hm (Tb hm l hu)
lemma Tc {K M:ℕ} {b:E} (hb:b∈H M) (a4:b≠0) (a6:M ≤ K):∑ e∈mD K,chi ((b*e).coeff (K-1))=0:=by
 obtain ⟨h,a5,a3⟩:∃ j < M,b.coeff j=1:=by
  by_contra hall;push Not at hall;apply a4;ext j
  by_cases hj:j < M;exact (G1 _).resolve_right (hall j hj);exact (Gh M b).mp hb j (by omega)
 refine sum_involution (λe _=>e+X^(K-1 - h))
  (λe _=>by rw[H1,T,J1,I (by omega),show K-1 - (K-1 - h)=h by omega,a3,Ga];simp[chi])
  (λe _ _ he=>by
   have:=Bp (λp:E=>p.coeff (K-1 - h)) he;rw[T,Cf,I rfl] at this
   rcases G1 (e.coeff (K-1 - h)) with h0|h1
   · simp[h0] at this
   · simp[h1,G2] at this)
  (λe a1=>by obtain ⟨a2,a0⟩:=(N4 K e).mp a1;exact (N4 K _).mpr (by simpa[a0] using Gd a2 (.inr (by rw[B6,a0];omega))))
  (λe _=>G5 _ _)
lemma Td {M:ℕ} (a5:Sec3Props) (hM:1 ≤ M) {m a b:E} (hm:m.Monic) (ha:a∈coprimeLt m) (hb:b∈H M):Filter.Tendsto (λn=>(r n (boxTheta n (m,a,b)))^2) Filter.atTop (nhds (if b=0 then (ramanujanAvg m a)^2 else 0)):=by
 let K:=2*M+1;have:Nonempty (Ω m M):=Ω_ne hm hM;let b3:=H2 (Ω m M);have:Nonempty (Pm m×Sm M):=⟨(b3.1,b3.2.1)⟩
 let a2:ℕ→ Pm m→ Sm M→ ℝ:=λn u s=>(((W n).filter λw=>primWalk m w (u0 m)=u.1∧Kt K n (aux w)=s.1).card:ℝ)
 let e:ℕ→ Ω m M→ ℝ:=λt x=>
  if x.2.2=0 then Rn (K+1+t)*a2 (K+1+t) x.1 x.2.1
  else Rn (K+t)*(Kd^2)⁻¹*a2 (K+t) x.1 x.2.1
 have a4:∀ n,K ≤ n→ ∀ g:P3→ P3→ ℝ,∑ u:Pm m,∑ s:Sm M,a2 n u s*g u.1 s.1=∑ w∈W n,g (primWalk m w (u0 m)) (Kt K n (aux w)):=λn hn g=>by
   have b9:∀ w∈W n,primWalk m w (u0 m)∈PrimSet m∧Kt K n (aux w)∈O M:=λw hw=> ⟨Tb hm w (K2 hm),N3 hM hn hw⟩
   rw[←sum_fiberwise_of_maps_to (s:=W n) (t:=(univ:Finset (Pm m×Sm M)))
     (g:=λw=>if h:primWalk m w (u0 m)∈PrimSet m∧Kt K n (aux w)∈O M then (⟨_,h.1⟩,⟨_,h.2⟩) else H2 _) (λ _ _=>Hm _),He]
   refine Sc λu _=>Sc λs _=>?_
   have c0:(W n).filter (λw=>(if h:primWalk m w (u0 m)∈PrimSet m∧Kt K n (aux w)∈O M then (⟨_,h.1⟩,⟨_,h.2⟩) else H2 _)=(u,s))=(W n).filter (λw=>primWalk m w (u0 m)=u.1∧Kt K n (aux w)=s.1):=by ext w;simp only[Ep];exact and_congr_right λhw=>by rw[H6 (b9 w hw)];simp[Prod.ext_iff,Subtype.ext_iff]
   rw[c0,Sc λw hw=>by obtain ⟨h1,h2⟩:=(Ep.mp hw).2;rw[h1,h2],Bz,C0]
 have a7:∀ t,matVec (e t) (Rw m M)=e (t+1):=λt=>by
  funext ⟨u',s',b'⟩;unfold matVec;rw[sum_Ω];fin_cases b'
  · have b0:∀ (L:Finset E) (d n:ℕ) (c w:ℝ),K ≤ n→ (∀ q∈L,q.natDegree=d)→ c*w=Rn (n+d)→ n+d=K+2+t→∑ u:Pm m,∑ s:Sm M,(c*a2 n u s)*(∑ q∈L,if Rp m q u.1 u'.1 s.1 s'.1 then w else 0)=Rn (K+2+t)*∑ q∈L,∑ w0∈W n,if primWalk m (q::w0) (u0 m)=u'.1∧Kt K (K+2+t) (aux (q::w0))=s'.1 then (1:ℝ) else 0:=λL d n c w hn hL c4 b5=>by
      have hl:∑ u:Pm m,∑ s:Sm M,(c*a2 n u s)*(∑ q∈L,if Rp m q u.1 u'.1 s.1 s'.1 then w else 0)=Rn (n+d)*∑ u:Pm m,∑ s:Sm M,a2 n u s*(∑ q∈L,if Rp m q u.1 u'.1 s.1 s'.1 then (1:ℝ) else 0):=by simp_rw[Bw];refine Sc λ _ _=>Sc λ _ _=>Sc λ _ _=>by split_ifs<;>[(rw[←c4];ring);simp]
      rw[hl,b5,a4 n hn (λu s=>∑ q∈L,if Rp m q u u'.1 s s'.1 then (1:ℝ) else 0),By];exact Bp _ (Sc λq hq=>Sc λw0 _=>by dsimp only[Rp];rw[primWalk,←b5,←hL q hq,←Kw (K:=K) hn])
    have hp:2*Kd≠0:=Cg (by norm_num) Kf;have h1:=b0 Hn 1 (K+1+t) (Rn (K+1+t)) (2*Kd)⁻¹ (by omega) (λq hq=>((Jn q).mp hq).2)
     (by dsimp[Rn];rw[←E9,←Cs hp];congr 1;ring) (by omega)
    have h2:=b0 Hp 2 (K+t) (Rn (K+t)*(Kd^2)⁻¹) (1 / 4:ℝ) (by omega) (λq hq=>((Jp q).mp hq).2)
     (by dsimp[Rn];rw[C5,show (Kd^2)⁻¹*(1 / 4:ℝ)=(2*Kd)^(-2:ℤ) by rw[show (-2:ℤ)=-((2:ℕ):ℤ) from rfl,Cq,Cr];field_simp [Kf];ring,←Cs hp];congr 1;ring) (by omega)
    simp_rw[Cm,e,ite_true,show (1:Fin 2)≠0 by decide,ite_false,Rw];rw[h1,h2,←H1,show K+1+t=K+t+1 by omega,←K1 (K+t) λw=>if primWalk m w (u0 m)=u'.1∧Kt K (K+2+t) (aux w)=s'.1 then (1:ℝ) else 0];simp only[a2,sum_boole,show K+1+(t+1)=K+2+t by omega,show K+t+2=K+2+t by omega];exact (I rfl).symm
  · simp only[e,H9,↓reduceIte,Rw,Bg,B7];rw[Bx u']
    · rw[Bx s']<;>[simp[show K+(t+1)=K+1+t by omega];(intro _ _ hs;simp[hs.symm]);(intro h;exact absurd (Hm s') h)];ring
    · intro _ _ hu;exact Bv λ _ _=>by simp[hu.symm]
    · exact Au
 have b1:∀ t,matVec (e 0) (matPow (Rw m M) t)=e t:=λt=>by
  induction t with|zero=>funext x;simp[matVec,matPow]|succ t ih=>rw[Rt,ih,a7 t]
 let S0:=∑ x:Ω m M,e 0 x;let a0:=∑ x:Ω m M,Rx m M x;have a6:0 < a0:=sum_pos (λx _=>Rz m M x) univ_nonempty
 have b7:0 < S0:=by
  have c6:∑ u:Pm m,∑ s:Sm M,e 0 (u,s,0) ≤ S0:=by
   rw[show S0=∑ u,∑ s,(e 0 (u,s,0)+e 0 (u,s,1)) from sum_Ω _]
   exact E0 λ _ _=>E0 λ _ _=>Eu (by simp only[e,H9];have:=Ke;positivity)
  have c7:∑ u:Pm m,∑ s:Sm M,e 0 (u,s,0)=Rn (K+1)*(F (K+1):ℝ):=by
   have:=a4 (K+1) (by omega) λ _ _=>(1:ℝ);simp only[C6,Bz,Jy,C0] at this
   simp only[e,↓reduceIte,B7,←Bw];rw[this]
  linarith [Eg (E1 (Eg (by norm_num:(0:ℝ) < 2) Ke) (-((K+1:ℕ):ℤ))) (Nat.cast_pos.mpr (Jz (K+1)))]
 let π:Ω m M→ ℝ:=λx=>(S0 / a0)*Rx m M x
 obtain ⟨K0,δ,ν,c5,hδ0,hδ1,hν0,hν1,b2⟩:=Ta (Rw m M) (Rv (Rw m M) (Ry m M) (T8 a5 hm hM) (T9 a5 hm hM))
 have c2:Filter.Tendsto (λt=>l1Dist (e t) π) Filter.atTop (nhds 0):=by
  simpa[b1] using a5.2.2.2 (Ω m M) (Rw m M) π ν (e 0) K0 δ c5 hδ0 hδ1 (Ry m M) (T0 hm hM) hν0 hν1
   (by funext y;have:=E5 (T1 hm hM) y;simp only[matVec,π,C5,←Bw] at this ⊢;rw[this])
   b2 (by rw[show ∑ x,π x=(S0 / a0)*a0 by simp only[π,←Bw,a0]];field_simp [a6.ne'];rfl)
 have a8:∀ g:P3→ P3→ ℝ,(∀ u s,|g u s|≤ 1)→ Filter.Tendsto (λt=>Rn (K+1+t)*∑ w∈W (K+1+t),g (primWalk m w (u0 m)) (Kt K (K+1+t) (aux w)))
    Filter.atTop (nhds ((S0 / a0)*(∑ u∈PrimSet m,∑ s∈Kq M,Kk M s*g u s))):=λg c3=>by
  have heq:∀ t,Rn (K+1+t)*∑ w∈W (K+1+t),g (primWalk m w (u0 m)) (Kt K (K+1+t) (aux w))=∑ u:Pm m,∑ s:Sm M,e t (u,s,0)*g u.1 s.1:=λt=>by
   rw[←a4 (K+1+t) (by omega) g,Bw];exact Sc λ _ _=>by rw[Bw];exact Sc λ _ _=>by simp[e,C5]
  have hl:(S0 / a0)*(∑ u∈PrimSet m,∑ s∈Kq M,Kk M s*g u s)=∑ u:Pm m,∑ s:Sm M,π (u,s,0)*g u.1 s.1:=by
   rw[←Ed (PrimSet m) (λu=>∑ s∈Kq M,Kk M s*g u s),Bw];refine Sc λu _=>?_
   rw[show ∑ s∈Kq M,Kk M s*g u.1 s=∑ s∈O M,Kk M s*g u.1 s from
     (C2 (Cy _ _) λs hs hn=>by rw[show Kk M s=Kj M 0 s.1 s.2 from rfl,Cu (not_lt.mp λhp=>hn (Ep.mpr ⟨hs,hp⟩)) (Km M 0 s.1 s.2),Bm]).symm,
    ←Ed (O M) (λs=>Kk M s*g u.1 s),Bw];exact Sc λ _ _=>by simp[π,Rx,C5]
  simp_rw[heq];rw[hl,Metric.tendsto_atTop];intro ε hε;obtain ⟨t9,hT⟩:=Metric.tendsto_atTop.mp c2 ε hε;refine ⟨t9,λt ht=>Bh ?_ (by simpa[Real.dist_eq,l1Dist] using hT t ht)⟩;rw[Real.dist_eq,show (∑ u,∑ s,e t (u,s,0)*g u.1 s.1)-(∑ u,∑ s,π (u,s,0)*g u.1 s.1)=∑ u,∑ s,(e t (u,s,0) - π (u,s,0))*g u.1 s.1 by simp_rw[←sum_sub_distrib,sub_mul]]
  calc _ ≤ ∑ u:Pm m,∑ s:Sm M,|(e t (u,s,0) - π (u,s,0))*g u.1 s.1|:=Cv (Et _ _) (E0 λ _ _=>Et _ _)
   _ ≤ ∑ u:Pm m,∑ s:Sm M,|e t (u,s,0) - π (u,s,0)|:=E0 λu _=>E0 λs _=>by rw[Ec];exact mul_le_of_le_one_right (Eb _) (c3 u.1 s.1)
   _ ≤ ∑ u:Pm m,∑ s:Sm M,(|e t (u,s,0) - π (u,s,0)|+|e t (u,s,1) - π (u,s,1)|):=E0 λ _ _=>E0 λ _ _=>Eu (Eb _)
   _=|l1Dist (e t) π|:=by rw[l1Dist,←sum_Ω (λx=>|e t x - π x|),abs_of_nonneg (C1 λ _ _=>Eb _)]
 have a3:(S0 / a0)*(∑ _∈PrimSet m,∑ s∈Kq M,Kk M s*1)=(S0 / a0)*((PrimSet m).card:ℝ)*(2:ℝ)^(3*M+1):=by simp only[C6,Nw hM,Bz,C0];ring
 have a1:0 < (PrimSet m).card:=card_pos.mpr ⟨u0 m,K2 hm⟩;have a9:=(a8 (λu s=>chi (resMod m (a*u.1))*chi ((b*s.1).coeff (K-1))) λ _ _=>by rw[Ec,Gb,Gb,C7]).div
  (a8 (λ _ _=>1) λ _ _=>by norm_num) (by rw[a3];exact Cg (Cg (div_ne_zero b7.ne' a6.ne') (Nat.cast_ne_zero.mpr a1.ne')) (Bj _ (by norm_num)))
 rw[show ((S0 / a0)*(∑ u∈PrimSet m,∑ s∈Kq M,Kk M s*(chi (resMod m (a*u.1))*chi ((b*s.1).coeff (K-1))))) /
   ((S0 / a0)*(∑ _∈PrimSet m,∑ s∈Kq M,Kk M s*1))=ramanujanAvg m a*((2:ℝ)^(-((K:ℕ):ℤ))*∑ pt∈mD K,chi ((b*pt).coeff (K-1))) by
  rw[a3,show (∑ u∈PrimSet m,∑ s∈Kq M,Kk M s*(chi (resMod m (a*u.1))*chi ((b*s.1).coeff (K-1))))=(∑ u∈PrimSet m,chi (resMod m (a*u.1)))*(∑ pt∈mD K,(2:ℝ)^M*chi ((b*pt).coeff (K-1))) by
   rw[E6];refine Sc λ _ _=>?_
   rw[show Kq M=mD K×ˢ(mD (2*M) ∪ mD (2*M-1)) from rfl,E7,Bw];refine Sc λpt c1=>?_
   rw[←Nv hM c1,E6,Bw];exact Sc λ _ _=>by ring]
  rw[←Bw];unfold ramanujanAvg
  have b8:(2:ℝ)^M / (2:ℝ)^(3*M+1)=(2:ℝ)^(-((K:ℕ):ℤ)):=by rw[show (-((K:ℕ):ℤ))=(M:ℤ)-((3*M+1:ℕ):ℤ) by omega,zpow_sub₀ (by norm_num:(2:ℝ)≠0)];norm_cast
  field_simp [div_ne_zero b7.ne' a6.ne',Nat.cast_ne_zero.mpr a1.ne'];rw[←b8];field_simp] at a9
 have b4:=(a9.abs).pow 2;rw[show|ramanujanAvg m a*((2:ℝ)^(-((K:ℕ):ℤ))*∑ pt∈mD K,chi ((b*pt).coeff (K-1)))|^2=if b=0 then (ramanujanAvg m a)^2 else 0 by
  rw[sq_abs];split_ifs with b6
  · subst b6;simp only[Bm,Cw,chi,↓reduceIte,Bz,N5,C0,C6,Hk,Hl];rw[show (2:ℝ)^(-((K:ℕ):ℤ))*(2:ℝ)^K=1 by rw[Cq,Cr,Cp (by positivity)],C6]
  · rw[Tc hb b6 (by omega)];simp] at b4
 exact (Filter.tendsto_add_atTop_iff_nat (K+1)).mp (by simpa[Nat.add_comm] using b4.congr (λt=>by
  congr 1;simp only[Pi.div_apply,Nat.add_comm (K+1) t];rw[Jm hm ha (λ _ hw=>Jv hw) (by omega)];congr 1;rw[Bz,Jy,C0,C6,mul_div_mul_left _ _ (zpow_ne_zero _ (Cg (by norm_num) Kf)),div_eq_inv_mul];congr 2;funext w;rw[Kc hm w,Je (K:=K) (n:=t+(K+1)) (p:=cont w) hb (by dsimp[K];omega) (by omega)];rfl))
end
end Sec4
theorem sec4_box_limit (hSec3 : Sec3Props) (M : ℕ) :
  Filter.Tendsto (fun n => B n M) Filter.atTop (nhds (L M)) := by
 by_cases hM0:M=0
 · subst hM0;simp_rw[show ∀ n,B n 0=0 from fun n=>by simp[B,BoxFinset,BoxTuple,Sec4.Gt],show L 0=0 from by simp[L,Sec4.Gt]];exact tendsto_const_nhds
 · have hM1:1 ≤ M:=by omega
   have hsum:Filter.Tendsto (fun n=>∑ t∈BoxTuple M,(r n (boxTheta n t))^2) Filter.atTop
     (nhds (∑ t∈BoxTuple M,if t.2.2=0 then (ramanujanAvg t.1 t.2.1)^2 else 0)):=
    tendsto_finsetSum _ fun ⟨_,_,_⟩ ht=>let ⟨hm,_,ha,hb⟩:=Sec4.Jg ht;Sec4.Td hSec3 hM1 hm ha hb
   rw[show (∑ t∈BoxTuple M,if t.2.2=0 then (ramanujanAvg t.1 t.2.1)^2 else 0)=L M by
    unfold BoxTuple L;rw[Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _=>?_;rw[Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun a _=>?_
        rw[Finset.sum_image (fun _ _ _ _ h=>(Prod.mk.inj (Prod.mk.inj h).2).2),Finset.sum_eq_single 0]
        · simp
        · intro _ _ hb;simp[hb]
        · intro h;exact absurd ((Sec4.Y M 0).mpr (.inl rfl)) h
      · intro _ _ _ _ hne;exact Finset.disjoint_left.mpr fun _ h1 h2=>by
         rcases Finset.mem_image.mp h1 with ⟨_,_,rfl⟩;rcases Finset.mem_image.mp h2 with ⟨_,_,he⟩;exact hne (Prod.mk.inj (Prod.mk.inj he).2).1.symm
    · intro _ _ _ _ hne;exact Finset.disjoint_left.mpr fun _ h1 h2=>by
       rcases Finset.mem_biUnion.mp h1 with ⟨_,_,h1'⟩;rcases Finset.mem_image.mp h1' with ⟨_,_,rfl⟩
       rcases Finset.mem_biUnion.mp h2 with ⟨_,_,h2'⟩;rcases Finset.mem_image.mp h2' with ⟨_,_,he⟩;exact hne (Prod.mk.inj he).1.symm] at hsum
   exact hsum.congr' (Filter.eventually_atTop.mpr ⟨4*M+2,fun n hn=>by unfold B BoxFinset;exact (Finset.sum_image (f:=fun x=>(r n x)^2) (Sec4.Jj hM1 hn)).symm⟩)
theorem main_proof :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((2 : ℝ) ^ n * (Nat.fib (n + 1) : ℝ) ^ 2))
      Filter.atTop (nhds C₀) :=
  sec1_main_of_halfA_halfB
    (sec1_halfA_tail sec2_prop_pcoin sec2_prop_pM)
    (sec4_box_limit sec3_props)
    sec3_props.1
end Oeisa398229Proof
theorem OMA.solution : type_of% @OMA.S_oeis_a398229_c2.main := Oeisa398229Proof.main_proof
