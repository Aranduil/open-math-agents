import OMAStatements.S_mo_308964

/-!
取 a = -1/q，q 为素数。清分母后得到 Y² + q^(n-1) Z^n = X^n。
把每一项写成两个指数不超过 13 的幂的乘积，限制六个底数的乘积。
H1 至 H4 合起来给出满足该限制的本原三元组的有限性。
清分母引理推广了 lefttosolve2/open-math-agents 的 mo-308964.R1（Apache-2.0）。
-/

namespace OMA.R_mo_308964_R2

lemma triples : ∃ S : Set (ℕ × ℕ × ℕ), ∀ t, t ∈ S ↔
    ∃ X Y Z q n : ℕ, 4 < n ∧ 0 < q ∧ 0 < Y ∧ 0 < Z ∧
      (Y^2).Coprime (q^(n-1)*Z^n) ∧ Y^2 + q^(n-1)*Z^n = X^n ∧
      (Y^2,q^(n-1)*Z^n,X^n) = t :=
  ⟨_,fun _ => Iff.rfl⟩

private lemma denReduced {q : ℚ} {a b : ℤ} (hb : 0 < b) (hc : IsCoprime a b)
    (he : q = (a : ℚ) / b) : (q.den : ℤ) = b := by
  rw [he]
  exact Rat.den_div_eq_of_coprime hb (Int.isCoprime_iff_nat_coprime.mp hc)

private lemma clear {q n : ℕ} (hq : q.Prime) (hn : 4 < n) {x y : ℚ}
    (he : x ^ n - 1 / q = y ^ 2) :
    ∃ X Y Z : ℕ, 0 < Y ∧ 0 < Z ∧ (Y^2).Coprime (q^(n-1)*Z^n) ∧
      Y^2 + q^(n-1)*Z^n = X^n := by
  let Y := y.num
  let B : ℤ := y.den
  let D : ℤ := x.den
  let Q : ℤ := q
  have hp : Prime Q := Int.prime_iff_natAbs_prime.mpr (by simpa [Q] using hq)
  have hQ : 0 < Q := by unfold Q; exact_mod_cast hq.pos
  have hB : 0 < B := by unfold B; exact_mod_cast y.den_pos
  have hD : 0 < D := by unfold D; exact_mod_cast x.den_pos
  have cy : IsCoprime Y B := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa [Y,B] using y.reduced
  have ey : y = (Y : ℚ) / B := by simpa [Y,B] using (Rat.num_div_den y).symm
  have ed : ((x ^ n).den : ℤ) = D ^ n := by simp [Rat.den_pow,D]
  have hx : x ^ n = ((Y : ℚ) / B) ^ 2 + 1 / Q := by
    rw [← ey]
    simp only [Q,Int.cast_natCast]
    linarith
  -- 若 q 不整除 B，则 x^n 的最简分母中 q 恰出现一次，矛盾。
  have be : Q ∣ B := by
    by_contra ho
    have hcop := (hp.coprime_iff_not_dvd.mpr ho).symm
    have hc : IsCoprime (Q * Y ^ 2 + B ^ 2) (Q * B ^ 2) := by
      apply IsCoprime.mul_right
      · rw [add_comm]
        exact hcop.pow_left.add_mul_left_left _
      · have h1 : IsCoprime (Q * Y ^ 2) (B ^ 2) :=
          hcop.symm.pow_right.mul_left cy.pow_left.pow_right
        simpa using h1.add_mul_left_left 1
    have eb : D ^ n = Q * B ^ 2 := by
      rw [← ed]
      apply denReduced (by positivity) hc
      rw [hx]
      push_cast
      field_simp
    have hdv := hp.dvd_of_dvd_pow (show Q ∣ D ^ n by rw [eb]; exact dvd_mul_right Q _)
    have h4 := (pow_dvd_pow_of_dvd hdv 2).trans (pow_dvd_pow D (show 2 ≤ n by omega))
    rw [eb, sq Q] at h4
    exact ho (hp.dvd_of_dvd_pow (Int.dvd_of_mul_dvd_mul_left hQ.ne' h4))
  obtain ⟨b,hb⟩ := be
  rw [hb] at hB cy hx
  have bpos := pos_of_mul_pos_right hB hQ.le
  have hc : IsCoprime (Y ^ 2 + Q * b ^ 2) ((Q * b) ^ 2) := by
    apply IsCoprime.pow_right
    rw [show Q * b ^ 2 = Q * b * b by ring]
    exact cy.pow_left.add_mul_left_left _
  have heq : x ^ n = ((Y ^ 2 + Q * b ^ 2 : ℤ) : ℚ) / (((Q * b) ^ 2 : ℤ) : ℚ) := by
    rw [hx]
    push_cast
    field_simp
  have ep : D ^ n = (Q * b) ^ 2 := ed.symm.trans (denReduced (by positivity) hc heq)
  have ex : x = (x.num : ℚ) / D := by simpa [D] using (Rat.num_div_den x).symm
  rw [← ep, Int.cast_pow, ex, div_pow] at heq
  have hdq : (D : ℚ) ≠ 0 := by positivity
  have hnum : x.num ^ n = Y ^ 2 + Q * b ^ 2 := by
    exact_mod_cast (div_left_inj' (pow_ne_zero n hdq)).mp heq
  have hdv := hp.dvd_of_dvd_pow (show Q ∣ D ^ n by
    rw [ep]; exact dvd_trans (dvd_mul_right Q b) (dvd_pow_self _ (by decide)))
  obtain ⟨Z,hZ⟩ := hdv
  have hz := pos_of_mul_pos_right (show 0 < Q * Z by rw [← hZ]; exact hD) hQ.le
  have hy : Y ≠ 0 := by
    intro hy
    exact (hp.coprime_iff_not_dvd.mp cy.of_mul_right_left.symm) (by rw [hy]; exact dvd_zero _)
  have hprod : Q^(n-1)*Z^n = Q*b^2 := by
    apply mul_left_cancel₀ hQ.ne'
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n),
      ← mul_pow,← hZ,ep,mul_pow,sq Q,mul_assoc]
  have eq : q^(n-1)*Z.natAbs^n = (Q*b^2).natAbs := by
    rw [← hprod,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
    simp [Q]
  refine ⟨x.num.natAbs,Y.natAbs,Z.natAbs,Int.natAbs_pos.mpr hy,Int.natAbs_pos.mpr hz.ne',?_,?_⟩
  · rw [eq,← Int.natAbs_pow]
    exact Int.isCoprime_iff_nat_coprime.mp
      (cy.of_mul_right_left.mul_right cy.of_mul_right_right.pow_right).pow_left
  · rw [eq,← Int.natAbs_pow,← Int.natAbs_pow,hnum]
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,Int.natCast_natAbs,Int.natCast_natAbs,Int.natCast_natAbs,
      abs_of_nonneg (sq_nonneg Y),abs_of_nonneg (show 0 ≤ Q*b^2 by positivity),
      abs_of_nonneg (show 0 ≤ Y^2+Q*b^2 by positivity)]

private lemma fromPoint :
  ∀ q : ℕ, q.Prime → ∀ n : ℕ, 4 < n → ∀ x y : ℚ, x^n - 1/q = y^2 →
    ∃ t ∈ triples.choose, q ≤ t.2.2 := by
  intro q hq n hn x y he
  obtain ⟨X,Y,Z,hy,hz,cp,eq⟩ := clear hq hn he
  have hpos : 0 < q^(n-1)*Z^n := Nat.mul_pos (pow_pos hq.pos _) (pow_pos hz n)
  refine ⟨(Y^2,q^(n-1)*Z^n,X^n), (triples.choose_spec _).mpr
    ⟨X,Y,Z,q,n,hn,hq.pos,hy,hz,cp,eq,rfl⟩,?_⟩
  · change q ≤ X^n
    exact (Nat.le_self_pow (show n-1 ≠ 0 by omega) q).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos hz n)).trans (by omega))

open Filter Real NumberField
open scoped Kronecker Classical

/- 用矩阵及其系数直接描述证书，使构造与排除证书的两端可以分别使用自己的表示。 -/
lemma probeSet {R C : Type} (fee h : ℝ) :
    ∃ S : Set (Fin 3 → Matrix R C ℤ), ∀ M, M ∈ S ↔
      (∀ i r c, |(M i r c:ℝ)| ≤ exp (3*h)) ∧
      (∃ d:Fin 3 → ℕ,(∀ i,0 < d i) ∧
        (Pairwise fun i j => (d i).Coprime (d j)) ∧
        (∀ i r c,(d i:ℤ) ∣ M i r c) ∧
        ∀ r c, |(M 0 r c:ℝ)| ≤ exp ((∑ i,log (d i)) - fee)) ∧
      ∀ i ≠ 0, ∀ r c c',M 0 r c*M i r c' = 0 :=
  ⟨_,fun _ => Iff.rfl⟩

open MvPolynomial in
lemma jetSet {I X R C' : Type} [Fintype R] [DecidableEq C'] {p s : ℕ} [Fact p.Prime]
    (z : I → X → ℤ) (M : I → Fin 3 → Matrix R C' (ZMod p)) (D r : ℝ) :
    ∃ S : Set I, ∀ t, t ∈ S ↔
      let A := MvPolynomial (X × Fin s) (ZMod p)
      let w (u : X × Fin s) := (p:ℝ)^u.2.val
      let J (i:I) (f g:A) :=
        let y (x:X) : TruncatedWittVector p s A :=
          (z i x : TruncatedWittVector p s A) +
          TruncatedWittVector.mk p (fun j => MvPolynomial.X (x,j))
        ∀ m ∈ (aeval (fun u : X × Fin s => (y u.1).coeff u.2) (f-g)).support,
          r < Finsupp.weight w m
      ∃ G:Matrix C' R A,
        (∀ c a, ∀ m ∈ (G c a).support, Finsupp.weight w m ≤ D) ∧
        (∀ i l c c',J i ((G*(M i 0).map (C (σ := X × Fin s))) c c')
          ((G*(M i l).map (C (σ := X × Fin s))) c c')) ∧
        ∀ c c',J t ((G*(M t 0).map (C (σ := X × Fin s))) c c')
          ((1:Matrix C' C' A) c c') :=
  ⟨_,fun _ => Iff.rfl⟩

def H1 : Prop :=
  OMA.R_mo_308964_R2.triples.choose.Infinite →
  ∃ (S:ℝ) (n:ℕ), 10^10 ≤ S ∧ 1 ≤ n ∧
    let N := ⌈exp (1000*n*S^200)⌉₊
    let gap : ℝ := 1+64*↑⌈exp (100*n*S^200)⌉₊/(1/S)
    ∃ (s:ℕ) (X:Type) (_:Fintype X) (_:DecidableEq X) (_:Nonempty X)
      (Q:ℕ) (k:ℝ) (z:Fin N → X → ℤ) (h:Fin N → ℝ),
      ↑s = S ∧ 10^6 ≤ s ∧ 2 ≤ Q ∧ (∃ l:ℕ,Q = 2^l) ∧
      Fintype.card X ≤ Q ∧ Q^2 ∣ n ∧ exp (S^225) ≤ k ∧
      (∀ i,k^2 ≤ h i) ∧ (∀ i,k*log (Fintype.card X) ≤ h i) ∧
      (∀ i j,i < j → gap*h i ≤ h j) ∧
      (∀ i x, |(z i x:ℝ)| ≤ exp (2*h i/k)) ∧
      ∃ u:ℕ, ∃ᶠ T:ℕ in atTop,
        ∃ (R C:Type) (_:Fintype R) (_:Fintype C) (_:DecidableEq C)
          (_:Nonempty R) (_:Nonempty C) (M:Fin N → Fin 3 → Matrix R C ℤ),
          Fintype.card R ≤ T^u ∧ Fintype.card C ≤ T^u ∧
          log (Fintype.card R) ≤ n+log (Fintype.card C) ∧
          (∀ i,M i ∈ (probeSet (1/S*(T*h i)) (T*h i)).choose) ∧
          ∃ᶠ p:ℕ in atTop, ∃ _:Fact p.Prime, ∀ t,
            t ∈ (jetSet (p:=p) (s:=s) z (fun i l => (M i l).map Int.cast)
              (S^2*(T*(p:ℝ)^(s-1))) (1/S^3*(T*(p:ℝ)^(s-1)))).choose


/- 剩余域中允许稀疏错误的解码器和低秩分解。 -/
lemma residueSet {R C D U W : Type} [Fintype R] [DecidableEq C] [Fintype D]
    {N n : ℕ} (S : ℝ) (a : D → U) (b : D → W)
    (L : Fin N → Fin n → Matrix D D ℤ) (M : Fin N → Fin 3 → Matrix R C ℤ) (e:ℕ) :
    ∃ A : Set ℕ, ∀ p, p ∈ A ↔
      ∃ (_:Fact p.Prime) (V B:Type) (_:Fintype V) (_:Fintype B)
        (_:DecidableEq V) (_:DecidableEq B) (_:Nonempty V) (_:Nonempty B)
        (prj:Matrix B V (ZMod p)) (x:U → Matrix V B (ZMod p))
        (y:Fin N → Fin n → W → Matrix V B (ZMod p)),
        Fintype.card V ≤ p^e ∧ log (Fintype.card V) ≤ S^5+log (Fintype.card B) ∧
        (∀ u,prj*x u = 1) ∧ (∀ i j w,prj*y i j w = 1) ∧
        (∀ j, ∃ E F : Fin N → Matrix (D × V) (D × B) (ZMod p),
          (∀ i, Matrix.of (fun (d,v) (f,t) => (L i j d f:ZMod p)*
            (x (a f) v t - y i j (b d) v t)) = E i + F i) ∧
          ((Matrix.of (fun z t => E z.1 z.2 t) :
            Matrix (Fin N × (D × V)) (D × B) (ZMod p)).rank:ℝ)
            ≤ exp (-(1/S^5)*S^200)*Fintype.card (D × B) ∧
          ∀ i, ((F i).rank:ℝ) ≤ exp (-(S^11)*S^200)*Fintype.card (D × B)) ∧
        ∀ (t:Fin N) (m:Fin n → W),
          ∃ g : Matrix ((Fin n → B) × C) ((Fin n → V) × R) (ZMod p),
            ∀ (i:Fin N) (P:Fin n → Matrix V B (ZMod p)) (J:Finset (Fin n)),
              (J.card:ℝ) ≤ 1/S^10*n → (∀ j ∉ J,P j = y i j (m j)) →
              let Q : Matrix (Fin n → V) (Fin n → B) (ZMod p) :=
                Matrix.of fun u v => ∏ j,P j (u j) (v j)
              let A (l:Fin 3) := (M i l).map (Int.cast : ℤ → ZMod p)
              (∀ l,g*(Q ⊗ₖ (A 0 - A l)) = 0) ∧
              (i = t → g*(Q ⊗ₖ A 0) =
                (Matrix.of (fun (u v : Fin n → B) => ∏ j,(prj*P j) (u j) (v j)))
                ⊗ₖ (1:Matrix C C (ZMod p))) :=
  ⟨_,fun _ => Iff.rfl⟩

lemma attainable (S:ℝ) (n:ℕ) :
    ∃ A:Set ℝ, ∀ h₀, h₀ ∈ A ↔
      let N := ⌈exp (1000*n*S^200)⌉₊
      let gap : ℝ := 1+64*↑⌈exp (100*n*S^200)⌉₊/(1/S)
      ∃ (R C D U W:Type) (_:Fintype R) (_:Fintype C) (_:Fintype D) (_:Fintype U) (_:Fintype W)
        (_:DecidableEq C) (_:DecidableEq D)
        (_:Nonempty R) (_:Nonempty C) (_:Nonempty D) (_:Nonempty U) (_:Nonempty W)
        (h:Fin N → ℝ) (M:Fin N → Fin 3 → Matrix R C ℤ)
        (a:D → U) (b:D → W) (L:Fin N → Fin n → Matrix D D ℤ),
        (∀ i,0 < h i) ∧ (∀ i j,i < j → gap*h i ≤ h j) ∧
        log (Fintype.card R) ≤ n+log (Fintype.card C) ∧
        (∀ i,M i ∈ (probeSet (1/S*h i) (h i)).choose) ∧
        (∀ u v,Nat.card {j // a j = u} = Nat.card {j // a j = v}) ∧
        (∀ u v,Nat.card {j // b j = u} = Nat.card {j // b j = v}) ∧
        log (Fintype.card U) ≤ S^200 ∧ log (Fintype.card W) ≤ S^20*S^200 ∧
        (∀ i j,(L i j).det ≠ 0) ∧
        (∀ i j y x, |(L i j y x:ℝ)| ≤ exp (1/S*h i/(4*n))) ∧
        (∀ i,h₀*(1+log (Fintype.card R)+log (Fintype.card C)+log (Fintype.card D)) ≤ h i) ∧
        ∃ e:ℕ, ∃ᶠ p:ℕ in atTop,p ∈ (residueSet S a b L M e).choose :=
  ⟨_,fun _ => Iff.rfl⟩

/- 张量坐标分解及其限制关系。用坐标等价关系表述，以便分别处理几何与算术估计。 -/
lemma layouts (S X : Type) :
    ∃ A : Set (S → X → X → Prop), ∀ r, r ∈ A ↔
      (∀ s,Equivalence (r s)) ∧
      (∀ x y,(∀ s,r s x y) → x = y) ∧
      ∀ (_:X) (f:S → X),∃ x,∀ s,r s x (f s) :=
  ⟨_,fun _ => Iff.rfl⟩

lemma restrictions {S X Y : Type} (L:S → X → X → Prop) (M:S → Y → Y → Prop)
    (T:X → ℂ) :
    ∃ A : Set (Y → ℂ), ∀ U, U ∈ A ↔
      ∃ f:X × Y → ℂ,
        (∃ (s:Finset S) (c:ℂ) (g:S → X × Y → ℂ),
          (∀ i,∀ x y:X × Y,L i x.1 y.1 ∧ M i x.2 y.2 → g i x = g i y) ∧
          ∀ x,f x = c * ∏ i ∈ s,g i x) ∧ ∀ y,U y = ∑ᶠ x,T x*f (x,y) :=
  ⟨_,fun _ => Iff.rfl⟩

lemma profiles (P : Type) :
    ∃ A:Set (∀ X:Type,(P → X → X → Prop) → (X → ℂ) → ℝ), ∀ v, v ∈ A ↔
    (∀ {X:Type} [Finite X] [Nonempty X] (L) (_:L ∈ (layouts P X).choose) (T),0 ≤ v X L T) ∧
    (∀ {X:Type} [Finite X] [Nonempty X] (L) (_:L ∈ (layouts P X).choose),v X L 0 = 0) ∧
    (∀ {X Y:Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      (L) (_:L ∈ (layouts P X).choose) (M) (_:M ∈ (layouts P Y).choose) (T U),
      U ∈ (restrictions L M T).choose → v Y M U ≤ v X L T) ∧
    (∀ {I:Type} [Fintype I] {X:I → Type} [∀ i,Finite (X i)] [∀ i,Nonempty (X i)]
      (L:∀ i,P → X i → X i → Prop) (_:∀ i,L i ∈ (layouts P (X i)).choose)
      (T:∀ i,X i → ℂ), v (∀ i,X i) (fun s x y => ∀ i,L i s (x i) (y i))
        (fun x => ∏ i,T i (x i)) = ∏ i,v (X i) (L i) (T i)) ∧
    ∀ s:Finset P, ∃ c:ℝ,0 ≤ c ∧
      ∀ {X:Type} [Finite X] [Nonempty X] (L) (_:L ∈ (layouts P X).choose),
        {a | ∃ x y, ¬ L a x y} ⊆ (s:Set P) →
        ∀ {I:Type} [Fintype I] [Nonempty I] (T:I → X → ℂ),∃ i,
          v X L (∑ i,T i) ≤ v X L (T i)*2^(c*Real.logb 2 (Nat.card I)) :=
  ⟨_,fun _ => Iff.rfl⟩

lemma planeProfiles :
    let P := EuclideanSpace ℝ (Fin 2)
    ∃ A:Set (∀ X:Type,(P → X → X → Prop) → (X → ℂ) → ℝ), ∀ v, v ∈ A ↔
      v ∈ (profiles P).choose ∧
      (∀ a b:P, let s : Finset P := {a,b}
        Real.logb 2 (v (↥s → Bool) (fun t x y => ∀ i:s,t = i.val → x i = y i)
          (fun x => if ∀ i j,x i = x j then 1 else 0)) = dist a b) ∧
      ∀ {S X:Type} [Finite X] [Nonempty X] (L) (_:L ∈ (layouts S X).choose) (T:X → ℂ)
        (p q:S → P) {a b:ℝ},0 ≤ a → 0 ≤ b →
        let f (g:S → P) := Real.logb 2 (v X (fun t x y => ∀ i,g i = t → L i x y) T)
        f (fun i => a • p i+b • q i) ≤ a*f p+b*f q :=
  ⟨_,fun _ => Iff.rfl⟩

lemma heightProfiles :
    let P := EuclideanSpace ℝ (Fin 2)
    ∃ A:Set (∀ X:Type,(P → X → X → Prop) → (X → ℂ) → ℝ), ∀ v, v ∈ A ↔
      v ∈ planeProfiles.choose ∧
      ∀ {X:Type} [Fintype X] [Nonempty X] (L) (_:L ∈ (layouts P X).choose) (T:X → ℚ),
        T ≠ 0 → (∀ i,IsIntegral ℤ (T i)) →
        ∀ (a:(ℚ →+* ℂ) → ℝ) (b δ:ℝ),0 < δ → ∑ σ,(a σ+b) < 0 →
          ¬ ∀ᶠ n:ℕ in atTop,
            let Cheap (E:(Fin n → X) → ℚ) :=
              v (Fin n → X) (fun s x y => ∀ i,L s (x i) (y i))
                ((Rat.castHom ℂ) ∘ ((fun x : Fin n → X => ∏ i,T (x i)) - E)) ≤
              Real.exp (n*(Real.log (v X L ((Rat.castHom ℂ) ∘ T)) - δ))
            (∀ σ:ℚ →+* ℂ, ∃ E,Cheap E ∧ ‖WithLp.toLp 2 (σ ∘ E)‖ ≤ exp (n*a σ)) ∧
            (∃ E,Cheap E ∧ ∃ (k:ℤ) (d:ℕ),Odd d ∧ (2:ℝ)^(-k) ≤ exp (n*b) ∧
              ∀ i,IsIntegral ℤ (E i*2^(-k)*d:ℚ)) :=
  ⟨_,fun _ => Iff.rfl⟩

def H2 : Prop :=
  (∃ (S:ℝ) (n:ℕ), 10^10 ≤ S ∧ 1 ≤ n ∧
    let N := ⌈exp (1000*n*S^200)⌉₊
    let gap : ℝ := 1+64*↑⌈exp (100*n*S^200)⌉₊/(1/S)
    ∃ (s:ℕ) (X:Type) (_:Fintype X) (_:DecidableEq X) (_:Nonempty X)
      (Q:ℕ) (k:ℝ) (z:Fin N → X → ℤ) (h:Fin N → ℝ),
      ↑s = S ∧ 10^6 ≤ s ∧ 2 ≤ Q ∧ (∃ l:ℕ,Q = 2^l) ∧
      Fintype.card X ≤ Q ∧ Q^2 ∣ n ∧ exp (S^225) ≤ k ∧
      (∀ i,k^2 ≤ h i) ∧ (∀ i,k*log (Fintype.card X) ≤ h i) ∧
      (∀ i j,i < j → gap*h i ≤ h j) ∧
      (∀ i x, |(z i x:ℝ)| ≤ exp (2*h i/k)) ∧
      ∃ u:ℕ, ∃ᶠ T:ℕ in atTop,
        ∃ (R C:Type) (_:Fintype R) (_:Fintype C) (_:DecidableEq C)
          (_:Nonempty R) (_:Nonempty C) (M:Fin N → Fin 3 → Matrix R C ℤ),
          Fintype.card R ≤ T^u ∧ Fintype.card C ≤ T^u ∧
          log (Fintype.card R) ≤ n+log (Fintype.card C) ∧
          (∀ i,M i ∈ (probeSet (1/S*(T*h i)) (T*h i)).choose) ∧
          ∃ᶠ p:ℕ in atTop, ∃ _:Fact p.Prime, ∀ t,
            t ∈ (jetSet (p:=p) (s:=s) z (fun i l => (M i l).map Int.cast)
              (S^2*(T*(p:ℝ)^(s-1))) (1/S^3*(T*(p:ℝ)^(s-1)))).choose) →
  ∃ (S:ℝ) (n:ℕ), 10^10 ≤ S ∧ 1 ≤ n ∧ ∀ x:ℝ,x ∈ (attainable S n).choose

def H3 : Prop :=
  heightProfiles.choose.Nonempty →
  ¬ (∃ (S:ℝ) (n:ℕ), 10^10 ≤ S ∧ 1 ≤ n ∧ ∀ x:ℝ,x ∈ (attainable S n).choose)

def H4 : Prop := heightProfiles.choose.Nonempty

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_308964.main := by
  intro h₁ h₂ h₃ h₄
  have finite : triples.choose.Finite := Set.not_infinite.mp fun h => h₃ h₄ (h₂ (h₁ h))
  obtain ⟨M,hM⟩ := (finite.image (fun t => t.2.2)).bddAbove
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (M+1)
  refine ⟨-(1/(q:ℚ)),?_⟩
  rintro n hn ⟨x,y,h⟩
  rw [← sub_eq_add_neg] at h
  obtain ⟨t,ht,hle⟩ := fromPoint q hp n hn x y h
  exact Nat.not_succ_le_self M (hq.trans (hle.trans (hM ⟨t,ht,rfl⟩)))

end OMA.R_mo_308964_R2
