import OMAStatements.S_mo_341448

-- Original proof credit: @connoranderson.
-- Specialize one variable at all nontrivial (n+2)-th roots of unity.
-- The other variable then has only roots of unity as zeros.
open OMA.S_mo_341448 Polynomial Finset ComplexConjugate

private abbrev M := MvPolynomial (Fin 2) ℤ
private noncomputable def U : M →+* ℂ[X][X] :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) ![X,C X]
private noncomputable def edgeP : M →+* ℂ[X] := constantCoeff.comp U

-- A polynomial with nonzero constant coefficient and constant modulus
-- on more than twice its degree many unit roots must be constant.
private lemma rigidity (n : ℕ) (g : ℂ[X]) (h : g.coeff 0 ≠ 0) (d : g.natDegree*2 ≤ n)
    (r : ℝ) (hr : ∀ z : ℂ,z^(n+2)=1 → z ≠ 1 → ‖g.eval z‖=r) : g.natDegree=0 := by
  classical
  let f := g.reverse.map (starRingEnd ℂ)
  let S := (nthRootsFinset (n+2) (1:ℂ)).erase 1
  have size : #S=n+1 := by
    have u := (Complex.isPrimitiveRoot_exp (n+2) (by omega)).card_nthRootsFinset
    unfold S
    rw [card_erase_of_mem ((mem_nthRootsFinset (by omega : 0 < n+2) _).mpr (one_pow _)),u]
    rfl
  have e : g*f=C ((r:ℂ)^2)*X^g.natDegree := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ S ?_ ?_
    · intro z hz
      obtain ⟨ne,m⟩ := mem_erase.mp hz
      have w := (mem_nthRootsFinset (by omega : 0 < n+2) 1).mp m
      have u := Complex.norm_eq_one_of_pow_eq_one w (by omega)
      have v : conj z*z=1 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,u];norm_num
      let _ := invertibleOfNonzero (left_ne_zero_of_mul_eq_one v)
      have t := eval₂_reverse_mul_pow (starRingEnd ℂ) (conj z) g
      rw [invOf_eq_right_inv v,eval₂_at_apply] at t
      have a : eval z f=conj (eval z g)*z^g.natDegree := by
        rw [← t,mul_assoc,← mul_pow,v,one_pow,mul_one]
        unfold f;rw [eval_map]
      rw [eval_mul,a,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hr z w ne]
      simp
    rw [size]
    have t : f.natDegree ≤ g.natDegree := natDegree_map_le.trans (reverse_natDegree_le _)
    exact max_lt (natDegree_mul_le.trans_lt (by omega))
      (natDegree_mul_le.trans_lt (by rw [natDegree_C,natDegree_X_pow];omega))
  by_contra ne
  have x := congrArg (fun p : ℂ[X] => p.coeff 0) e
  have g0 : g ≠ 0 := fun e => h (by simp [e])
  simp [f,coeff_map,coeff_zero_reverse,coeff_X_pow,Ne.symm ne,h,g0] at x

private lemma onCircle (n : ℕ) (g : ℂ[X])
    (h : ∀ x : ℂ,eval x g=0 → x^(n+2)=1) : ‖g.coeff 0‖=‖g.leadingCoeff‖ := by
  classical
  have e : ‖g.roots.prod‖=1 := by
    have w : ∀ x ∈ g.roots, ‖x‖=1 := fun x hx =>
      Complex.norm_eq_one_of_pow_eq_one (h _ (isRoot_of_mem_roots hx)) (by omega)
    generalize g.roots=b at *
    induction b using Multiset.induction_on with
    | empty => simp
    | cons a b ih =>
      rw [Multiset.prod_cons,norm_mul,w a (by simp),one_mul]
      exact ih (fun x hx => w x (by simp [hx]))
  rw [(IsAlgClosed.splits g).coeff_zero_eq_leadingCoeff_mul_prod_roots]
  simp [e]

private lemma edgeBound (p : M) : (edgeP p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum p,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  rw [edgeP,RingHom.comp_apply,U,MvPolynomial.eval₂Hom_monomial,map_mul]
  simp only [Finsupp.prod,map_prod,map_pow,Int.coe_castRingHom, map_intCast]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast,zero_add]
  refine (natDegree_prod_le _ _).trans ((sum_le_sum ?_).trans (MvPolynomial.le_totalDegree hs))
  intro i hi
  fin_cases i <;> simp [constantCoeff_apply,zero_pow_eq]
  split <;> simp

private lemma triU (n : ℕ) : U (triangular (n+1)) =
    X*U (triangular n) + C (∑ b ∈ range (n+2),X^b) := by
  simp only [triangular,map_sum,map_mul,map_pow]
  rw [sum_range_succ',mul_sum]
  have x : U (MvPolynomial.X 0)=X := by simp [U]
  have y : U (MvPolynomial.X 1)=C X := by simp [U]
  simp [x,y,pow_succ',mul_sum,← mul_assoc,Nat.succ_sub_succ_eq_sub]

private lemma triZero : U (triangular 0)=1 := by simp [triangular]

private lemma triMonic (n : ℕ) : (U (triangular n)).Monic := by
  induction n with
  | zero => rw [triZero];exact monic_one
  | succ n ih =>
    rw [triU]
    apply (monic_X.mul ih).add_of_left
    refine degree_C_le.trans_lt ?_
    rw [← natDegree_pos_iff_degree_pos,natDegree_mul X_ne_zero ih.ne_zero,natDegree_X]
    omega

private lemma edgeTri (n : ℕ) : edgeP (triangular n) = ∑ i ∈ range (n+1),X^i := by
  cases n with
  | zero => simp [edgeP,triZero]
  | succ n =>
    unfold edgeP
    rw [RingHom.comp_apply,triU,map_add,map_mul]
    simp [constantCoeff_apply,-map_pow]

private lemma degreeTri (n : ℕ) : (triangular n).totalDegree ≤ n := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  apply MvPolynomial.totalDegree_finsetSum_le
  intro b hb
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.totalDegree_X_pow]
  simp only [mem_range] at ha hb
  omega

private noncomputable def cutP (z : ℂ) (p : M) := (U p).map (evalRingHom z)
private lemma diffP (x z : ℂ) (n : ℕ) :
    (x-z)*eval x (cutP z (triangular n)) =
      (∑ i ∈ range (n+2),x^i) - ∑ i ∈ range (n+2),z^i := by
  unfold cutP
  induction n with
  | zero => simp [triZero,sum_range_succ]
  | succ n ih =>
    have step (y : ℂ) : ∑ i ∈ range (n+2+1),y^i=y*(∑ i ∈ range (n+2),y^i)+1 := by
      rw [sum_range_succ']
      simp [pow_succ',mul_sum]
    rw [show n+1+2=n+2+1 by omega,step,step,triU,Polynomial.map_add,Polynomial.map_mul,
      map_X,map_C,eval_add,eval_mul,eval_X,eval_C]
    simp only [map_sum,map_pow,coe_evalRingHom,eval_X]
    linear_combination x*ih

private lemma modulus (n : ℕ) (p q : M) (e : triangular n=p*q) :
    ∃ r : ℝ,∀ z : ℂ,z^(n+2)=1 → z ≠ 1 → ‖eval z (edgeP p)‖=r := by
  have mon := triMonic n
  rw [e,map_mul,Monic,leadingCoeff_mul] at mon
  obtain ⟨c,hc,lc⟩ := Polynomial.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_,mon⟩)
  refine ⟨‖c‖,fun z hz ne => ?_⟩
  have a : ∑ i ∈ range (n+2),z^i=0 :=
    (mul_eq_zero.mp ((geom_sum_mul z (n+2)).trans (sub_eq_zero.mpr hz))).resolve_right (sub_ne_zero.mpr ne)
  have r (x : ℂ) (h : eval x (cutP z p)=0) : x^(n+2)=1 := by
    have t := diffP x z n
    rw [e,a,sub_zero] at t
    unfold cutP at t h
    rw [map_mul,Polynomial.map_mul,eval_mul,h,zero_mul,mul_zero] at t
    exact sub_eq_zero.mp (by rw [← geom_sum_mul,t.symm,zero_mul])
  have b : (cutP z p).coeff 0=eval z (edgeP p) := by
    rw [cutP,coeff_map,edgeP,RingHom.comp_apply,constantCoeff_apply]
    rfl
  rw [← b,onCircle n _ r,cutP,leadingCoeff_map_of_leadingCoeff_ne_zero _ (by simpa [← lc] using hc.ne_zero)]
  simp [← lc]

-- The specialization X₀ = 0 has degree n, so it preserves the
-- full degree of each factor. Apply rigidity to the smaller one.
private lemma smallFactor (n : ℕ) (p q : M) (e : triangular n=p*q)
    (h : p.totalDegree*2 ≤ n) (b : p.totalDegree+q.totalDegree ≤ n) : IsUnit p := by
  have eq := edgeTri n
  rw [e,map_mul] at eq
  have nz : (edgeP p).coeff 0 ≠ 0 := by
    have t := congrArg (fun z : ℂ[X] => z.coeff 0) eq
    simp [finsetSum_coeff,coeff_X_pow] at t
    exact left_ne_zero_of_mul_eq_one t
  obtain ⟨r,hr⟩ := modulus n p q e
  have z := rigidity n _ nz (by have := edgeBound p;omega) r hr
  have d : n ≤ (edgeP p*edgeP q).natDegree := by
    rw [eq]
    apply le_natDegree_of_ne_zero
    simp [finsetSum_coeff,coeff_X_pow]
  have hq := d.trans natDegree_mul_le
  have hp : p.totalDegree=0 := by have := edgeBound q;omega
  have v : MvPolynomial.constantCoeff p*MvPolynomial.constantCoeff q=1 := by
    rw [← map_mul,← e]
    simp [triangular,zero_pow_eq,mul_ite]
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp]
  exact (isUnit_iff_exists_inv.mpr ⟨_,v⟩).map MvPolynomial.C

theorem OMA.solution : type_of% @OMA.S_mo_341448.main := by
  intro n hn
  constructor
  · intro hu
    have h := hu.map (MvPolynomial.eval ![(1:ℤ),0])
    simp [triangular,zero_pow_eq,Int.isUnit_iff] at h
    omega
  intro p q e
  have t := (triMonic n).ne_zero
  rw [e,map_mul] at t
  have a : p ≠ 0 := by rintro rfl;simp at t
  have b : q ≠ 0 := by rintro rfl;simp at t
  have d := degreeTri n
  rw [e,MvPolynomial.totalDegree_mul_of_isDomain a b] at d
  rcases le_total p.totalDegree q.totalDegree with h|h
  · exact Or.inl (smallFactor n p q e (by omega) d)
  exact Or.inr (smallFactor n q p (e.trans (mul_comm _ _)) (by omega) (by omega))
