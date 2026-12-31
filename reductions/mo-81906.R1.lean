import OMAStatements.S_mo_81906
import Mathlib

/-!
用凸对数体积下界构造 Witt 消失链，再由赋范基的高度界导出有效子空间定理。
最后由单位方程的递降给出无解证书，与有解证书并行搜索。
体积和消失链的表述改编自 https://github.com/lsernau/abc-lean ，适配 Mathlib 4.33.1。
Copyright 2026 Anthropic, PBC. Apache-2.0.
-/
open NumberField Height IsDedekindDomain Module Real Matrix Filter Function
open scoped NNReal
open OMA.S_mo_81906
open Nat.Partrec (Code)
namespace OMA.R_mo_81906_R1

set_option maxHeartbeats 1500000 in
theorem optimalVolumeGain (K : Type) [Field K] [NumberField K] :
    let I := ℕ+ × ℕ
    let Z := fun n : I => ZMod n.1
    let Ω := ∀ i, Z i
    let G := {g : Equiv.Perm Ω // ∀ᶠ D : Finset I in atTop,
      ∃ e : Equiv.Perm (∀ i : D, Z i),
      (Equiv.piEquivPiSubtypeProd (· ∈ D) Z).symm.permCongr (e.prodCongr 1) = g}
    let idG : G := ⟨1, .of_forall fun D => ⟨1, (Equiv.piEquivPiSubtypeProd (· ∈ D) Z).symm.permCongrHom.map_one⟩⟩
    let U := I →₀ ℝ
    let L := G × (U × ℝ)
    let variance := fun ξ : U => ξ.sum fun i x => x^2 * log i.1
    let view := fun (p : L) (t : ℝ) =>
      (Setoid.ker (@Set.domRestrict I Z {i | t ≤ p.2.1 i})).comap p.1.1.symm
    let copy := fun (a : Fin 2) (ω : Ω) (i : I) => ω (i.1, 2*i.2+a)
    let decay := fun (c : ℝ≥0) (p : L) (t : ℝ) => ⨅ (s : ℝ) (_ : t ≤ c*s), view p s
    let Vol := fun R : Type => ∀ {m n : Type} [Fintype m] [Fintype n],
        Matrix m n R → (n → L) → ℝ
    let laws := fun (R : Type) [CommRing R] (V : Vol R) =>
      (∀ {m n : Type} [Fintype m] [Fintype n] (v : Matrix m n R) (p q : n → L),
        (∀ i, view (q i) = view (p i) ∧ (q i).2.2 = (p i).2.2) → V v q = V v p) ∧
      (∀ {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
        (l : Matrix m' m R) (v : Matrix m n R) (a : Matrix n n' R) (p : n → L) (q : n' → L),
        (∀ i j, a i j ≠ 0 → view (q j) = view (p i) ∧ (q j).2.2 ≤ (p i).2.2) →
        Fintype.card m' = Fintype.card m → v.mulVec.Surjective →
        (l*v*a).mulVec.Surjective → V (l*v*a) q ≤ V v p) ∧
      (∀ {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
        (v : Matrix m n R) (w : Matrix m' n' R) (p : n → L) (q : n' → L),
        V (fromBlocks v 0 0 w) (Sum.elim p q) = V v p + V w q ∧
        (∀ u, v.mulVec.Surjective → w.mulVec.Surjective →
          V v p + V w q ≤ V (fromBlocks v u 0 w) (Sum.elim p q))) ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n] (p : n → L),
        V (1 : Matrix n n R) p = ∑ i, (p i).2.2) ∧
      (∀ {m n : Type} [Fintype m] [Fintype n] (v : Matrix m n R), v.mulVec.Surjective →
        (∀ (p q : n → L), (∀ i, (q i).2.2 = (p i).2.2) →
          ((∃ g : G, ∀ i t, view (q i) t = (view (p i) t).comap g.1.symm) ∨
           (∃ c : Fin 2 → ℝ≥0, c 0 ^ 2 + c 1 ^ 2 = 1 ∧
             ∀ i t, view (q i) t = ⨅ a, (decay (c a) (p i) t).comap (copy a))) →
          V v q = V v p) ∧
        (∀ g : n → G, ConvexOn ℝ Set.univ (fun a : n → U × ℝ => V v fun i => (g i, a i))))
    let row := fun (R : Type) [CommRing R] (V : Vol R) (z : R) (p : L) (h : ℝ) =>
      V ((z • (1 : Matrix Unit Unit R)).fromCols (1 : Matrix Unit Unit R))
        (Sum.elim (fun _ => p) fun _ => (idG, 0, h))
    let B := 𝓞 (AlgebraicClosure K)
    let feasible := {r : ℝ | ∃ (J : Vol K) (D : HeightOneSpectrum (𝓞 K) → Vol B),
      laws K J ∧ (∀ v, laws B (D v)) ∧
      (∀ {m n : Type} [Fintype m] [Fintype n] (v : Matrix m n K), v.mulVec.Surjective →
        ∀ (c : ℝ≥0), 0 < c → ∀ p : n → L,
          J v (fun i => ((p i).1, c • (p i).2)) = c * J v p) ∧
      (∀ g ξ h, row K J 1 (g, ξ, h) 0 ≤ exp (h + variance ξ / 2)) ∧
      (∀ g ξ, row K J 1 (g, ξ, 6) 0 = row K J 1 (g, ξ, 1) (-5) + 5) ∧
      (∀ v (e : ℕ), ∀ z ∈ v.asIdeal ^ e,
        row B (D v) (algebraMap (𝓞 K) B z) (idG, 0, 0) (-e) = -e) ∧
      (∀ P : Finset (HeightOneSpectrum (𝓞 K)), ∀ {m n : Type} [Fintype m] [Fintype n]
        (v : Matrix m n (𝓞 K)), v.mulVec.Surjective → ∀ p,
        (∑ u ∈ P, log (Ideal.absNorm u.asIdeal) / finrank ℚ K *
          (J (v.map (algebraMap _ K)) p - D u (v.map (algebraMap _ B)) p)) ∈
          Set.Icc 0 (∑ j, log (∑ i, house (v j i : K)))) ∧
      (∀ g ξ, variance ξ = 12 →
        r ≤ row K J 1 (g, ξ, 1) 0 - row K J 1 (g, ξ, 1) (-5))}
    ∃! C : ℝ, IsLUB (insert 0 feasible) C := by
  intro I Z Ω G idG U L variance view copy decay Vol laws row B feasible
  classical
  let i : I := (2, 0)
  let ξ : U := Finsupp.single i (√(12 / log 2))
  have lg : 0 < log 2 := log_pos (by norm_num)
  have var : variance ξ = 12 := by
    simp [ξ, variance, -Real.sqrt_div, Finsupp.sum_single_index, Real.sq_sqrt (by positivity : 0 ≤ 12 / log 2),
      i, div_mul_cancel₀ _ lg.ne']
  have upper : BddAbove (insert 0 feasible) := by
    refine ⟨5, fun x hx => ?_⟩
    obtain rfl | hx := hx
    · norm_num
    obtain ⟨J, D, law, _, _, _, shift, _, _, low⟩ := hx
    have mono : row K J 1 (idG, ξ, 1) 0 ≤ row K J 1 (idG, ξ, 6) 0 := by
      let v := ((1 : Matrix Unit Unit K).fromCols (1 : Matrix Unit Unit K))
      have hv : v.mulVec.Surjective := fun y => ⟨Sum.elim 0 y, by simp [v]⟩
      let f (h : ℝ) : Unit ⊕ Unit → L :=
        Sum.elim (fun _ => (idG, ξ, h)) fun _ => (idG, 0, 0)
      have key := law.2.1 (1 : Matrix Unit Unit K) v (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K)
        (f 6) (f 1) (by
          intro a b ne
          have ab : a = b := by simpa [Matrix.one_apply] using ne
          subst b
          cases a <;> exact ⟨rfl, by norm_num [f]⟩)
        rfl hv (by simpa using hv)
      simpa only [Matrix.one_mul, Matrix.mul_one, row, one_smul, v, f] using key
    rw [shift] at mono
    exact (low idG ξ var).trans (sub_le_iff_le_add'.2 mono)
  have lub := isLUB_csSup (Set.insert_nonempty 0 feasible) upper
  exact ⟨_, lub, fun _ h => h.unique lub⟩

open MvPolynomial
open scoped NNReal
set_option maxHeartbeats 1800000 in
theorem polynomialVanishing (F : Type) [Field F] [NumberField F] :
    let ball := fun b : ℝ => {x : 𝓞 F | x ∈ (⊤ : Subring (𝓞 F)) ∧ house (x : F) ≤ Real.exp b}
    let small := fun (b : ℝ) (g : ℕ) (ι : Type) (f : MvPolynomial ι (𝓞 F)) =>
      ∀ P : ℕ → ℕ → MvPolynomial ι (𝓞 F) → Prop,
        (∀ {N d} (z : ℤ), z.natAbs ≤ N → P N d z) →
        (∀ {N M d a b}, P N d a → P M d b → P (N+M) d (a+b)) →
        (∀ {N d x a}, x ∈ C '' ball b ∪ Set.range X → P N d a → P N (d+1) (x*a)) →
        P (2^g) g f
    let discr := 8 * (1 + Real.log (finrank ℚ F)) + Real.log (rootDiscr F)
    ∃ P : Prop, P ↔
    ∀ (a s n Y : ℕ) (Λ H : ℝ), 0 < n → 256*n ≤ Y → a ∈ Set.Ioc s Y → 0 ≤ Λ →
      (Y : ℝ) ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) *
        (1 + Real.log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H →
      (Y : ℝ) ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + discr) ≤ H →
      ∀ M ∈ ball (Y ^ 12 * H - 1), M ≠ 0 →
      ∃ t : ℕ, Real.log t ∈ Set.Icc (H / Y ^ 8) (2 * (H / Y ^ 8)) ∧
      let k := Y ^ 20
      ∀ (ι : Type) [Fintype ι] (e : ι → ℕ) (u : ι) (η δ : Type) [Fintype δ]
        (l : Option η → ι) (D : δ → MvPolynomial η (𝓞 F)) (d : ℕ)
        (R : ι → MvPolynomial ((ι ⊕ η) ⊕ δ) (𝓞 F)),
      (∀ i, 0 < e i) → e u = 1 → (∀ o, e (l o) = e (l none)) →
      (∀ i, e i + (1+d) * e (l none) ≤ k) → Fintype.card ι ≤ a →
      ∀ (y : ι → 𝓞 F) (z : (ι ⊕ η) ⊕ δ → F),
      (∀ I : Finset δ, small Λ d η (∏ j ∈ I, D j)) →
      (∀ i, small Λ k _ (R i)) →
      (∀ i, y i ∈ ball (e i * Real.log t + 1)) →
      (∀ j, eval₂ (algebraMap _ F) (z ∘ Sum.inl) (rename Sum.inr (D j)) * z (.inr j) = 1) →
      (∀ i, z (.inl (.inl i)) = y i) →
      (∀ i, (y (l (some i)) : F) = z (.inl (.inr i)) * y (l none)) →
      eval (y ∘ l) (X none * ∑ i ∈ Finset.range (d+1),
        X none ^ (d-i) * rename some (homogeneousComponent i (∏ j, D j))) = M →
      (∀ i, aeval z (R i) = 0) → y u = t →
      ∀ N : ℕ, ∃ p : ℕ, N < p ∧ ∃ hp : Fact p.Prime,
      letI := hp
      let K := AlgebraicClosure (ZMod p)
      ∃ (S : Type) (rS : CommRing S),
      letI := rS
      ∃ alg : Algebra K S,
      letI := alg
      let B := (ι ⊕ η) ⊕ δ
      ∃ (σ : 𝓞 F →+* WittVector p K) (x : B → WittVector p S)
        (T : ℕ → Set (Valuation S ℝ≥0 × ℝ≥0)) (projK : S →ₐ[K] K),
      let f := (WittVector.map (algebraMap K S)).comp σ
      let W := fun (v : Valuation S ℝ≥0) (c : ℝ) (q : WittVector p S) =>
        ∀ j < n, (v (q.coeff j) : ℝ) ≤ Real.exp (p ^ j • c)
      let L := Σ _ : B, Fin n
      let wt : L → ℕ := fun v => p ^ (v.2 : ℕ) • (1 : B → ℕ) v.1
      let values := (restrictSupport K {b | Finsupp.weight wt b ≤ k*p^(n-1)}).map
        (aeval (R := K) (fun v : L => (x v.1).coeff v.2)).toLinearMap
      (∀ j, eval₂ f (x ∘ Sum.inl) (rename Sum.inr (D j)) * x (.inr j) = 1) ∧
      (∀ a, ∀ V ∈ T a, ∀ i, W V.1 V.2 (x i)) ∧
      (∀ a, ∀ G ∈ values,
        (∀ V ∈ T a, ∀ α ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
          (∀ i : ι, W V.1 (α * (e i + n : ℝ) + r) (eval₂ f x (X (.inl (.inl i))))) →
          (V.1 (WittVector.ghostComponent (n - 1) (eval₂ f x (X (.inl (.inl u)) ^ k)) * G) : ℝ) ≤
            Real.exp ((α * (k - 1 : ℝ) + k*r) * p ^ (n-1))) →
        (∀ V ∈ T (a+1), (V.1 G : ℝ) ≤ Real.exp (-(k * (V.2 : ℝ)) * p ^ (n-1))) ∧
        (a < s → projK G = 0)) ∧
      (∀ i a, ∀ V ∈ T a, W V.1 (-(k * (V.2 : ℝ))) (eval₂ f x (R i))) := by
  exact ⟨_, Iff.rfl⟩

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], exp (-5) ≤ (optimalVolumeGain K).exists.choose

def H2 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], (3 ^ 5 : ℝ)⁻¹ < (optimalVolumeGain K).exists.choose →
  (polynomialVanishing K).choose

def H3 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], (polynomialVanishing K).choose →
  let d :=  finrank ℚ K
  ∀ {ι φ:Type} [Fintype ι] [DecidableEq ι] [Fintype φ] [Nontrivial ι]
   (L J g:ℝ) (X:ℕ) (A:φ→Matrix ι ι (𝓞 K)) (Y:Matrix ι ι K) (t:ι→ℝ) (j:ι)
   (w:InfinitePlace K→φ) (v:FinitePlace K→φ)
   (a:InfinitePlace K→ι→ℝ) (b:FinitePlace K→ι→ℝ)
   (S:Finset (FinitePlace K)),
   let n := Fintype.card ι
   let q := Fintype.card φ
   let r := q+d
   let V := ∑ i, ((∑ u, u.mult*a u i)+∑ᶠ u, b u i)/d
   let M := fun c => (A c).map (algebraMap _ K)
   (∀ c, (M c).det≠0)→(∀ c i l, house (A c i l:K)≤exp L) →
   8*(1+log d)+log (rootDiscr K)≤L →
   (∑ u ∈ S, log (Ideal.absNorm u.maximalIdeal.asIdeal))/d≤L →
   (∀ u ∉ S, b u=0)→0≤a→0≤b →
   Y.det≠0→(∀ i l, absLogHeight₁ (Y i l)≤8*J) →
   (∀ (u:InfinitePlace K) i l, u ((M (w u)*ᵥ Y.col l) i)≤exp (a u i+t l)) →
   (∀ (u:FinitePlace K) i l, u ((M (v u)*ᵥ Y.col l) i)≤exp (b u i)) →
   8≤X→(∀ i, |t i|≤J)→0≤g→(∀ i≠j, t j+g≤t i) →
   2^(2^48*(5*(q+1)*n^2)*X^4*(max ((r+1)*n) X).size^3)*L≤J →
   V≤2*J→(2*n+1/8)*J≤(X+1)*(g-V-∑ i, t i) →
   (r:ℕ)*X*(logHeight (Y.col j)/d)≤J

def H4 : Prop :=
  (∀ {K : Type} [Field K] [NumberField K], let d := finrank ℚ K
  ∀ {ι φ:Type} [Fintype ι] [DecidableEq ι] [Fintype φ] [Nontrivial ι]
   (L J g:ℝ) (X:ℕ) (A:φ→Matrix ι ι (𝓞 K)) (Y:Matrix ι ι K) (t:ι→ℝ) (j:ι)
   (w:InfinitePlace K→φ) (v:FinitePlace K→φ)
   (a:InfinitePlace K→ι→ℝ) (b:FinitePlace K→ι→ℝ)
   (S:Finset (FinitePlace K)),
   let n := Fintype.card ι
   let q := Fintype.card φ
   let r := q+d
   let V := ∑ i, ((∑ u, u.mult*a u i)+∑ᶠ u, b u i)/d
   let M := fun c => (A c).map (algebraMap _ K)
   (∀ c, (M c).det≠0)→(∀ c i l, house (A c i l:K)≤exp L) →
   8*(1+log d)+log (rootDiscr K)≤L →
   (∑ u ∈ S, log (Ideal.absNorm u.maximalIdeal.asIdeal))/d≤L →
   (∀ u ∉ S, b u=0)→0≤a→0≤b →
   Y.det≠0→(∀ i l, absLogHeight₁ (Y i l)≤8*J) →
   (∀ (u:InfinitePlace K) i l, u ((M (w u)*ᵥ Y.col l) i)≤exp (a u i+t l)) →
   (∀ (u:FinitePlace K) i l, u ((M (v u)*ᵥ Y.col l) i)≤exp (b u i)) →
   8≤X→(∀ i, |t i|≤J)→0≤g→(∀ i≠j, t j+g≤t i) →
   2^(2^48*(5*(q+1)*n^2)*X^4*(max ((r+1)*n) X).size^3)*L≤J →
   V≤2*J→(2*n+1/8)*J≤(X+1)*(g-V-∑ i, t i) →
   (r:ℕ)*X*(logHeight (Y.col j)/d)≤J) →
  (∃ c : Code, ∀ (r k : ℕ) (l : List (PolyCode (r+r))) (p : PolyCode k)
    (g : Fin r → ℂˣ), Presents l g → (0 ∈ c.eval (inputCode l p) ↔ ¬HasZero g p)) ∧
  (∃ test : ℕ → ℕ → Bool, Primrec₂ test ∧
    ∀ (r k : ℕ) (l : List (PolyCode (r+r))) (p : PolyCode k) (g : Fin r → ℂˣ),
    Presents l g → ((∃ m, test (inputCode l p) m = true) ↔ HasZero g p))

open Primrec

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_81906.main := by
  intro lo vanish height search
  have h : (3 ^ 5 : ℝ)⁻¹ < exp (-5) := by
    rw [exp_neg, inv_lt_inv₀ (by norm_num) (exp_pos _)]
    have e := pow_lt_pow_left₀ Real.exp_one_lt_three (exp_pos _).le (by decide : (5 : ℕ) ≠ 0)
    rw [Real.exp_one_pow] at e
    simpa using e
  obtain ⟨⟨c,hc⟩,positive⟩ := search (fun {K} fk nk =>
    @height K fk nk (@vanish K fk nk (h.trans_le (lo K))))
  obtain ⟨test,testPrim,sp⟩ := positive
  let step (n m : ℕ) : Option ℕ :=
    if test n m then some 1 else if Code.evaln m c n = some 0 then some 0 else none
  have hs : Primrec₂ step :=
    Primrec.ite (Primrec.eq.comp testPrim (const true)) (const (some 1))
      (Primrec.ite (Primrec.eq.comp
        (Code.primrec_evaln.comp ((snd.pair (const c)).pair fst)) (const (some 0)))
        (const (some 0)) (const none))
  obtain ⟨q,hq⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt hs.to_comp))
  refine ⟨q, fun r k l p g h => ?_⟩
  let n := inputCode l p
  have hy : (∃ m, test n m = true) ↔ HasZero g p := sp r k l p g h
  have hn : (∃ m, Code.evaln m c n = some 0) ↔ ¬HasZero g p :=
    Code.evaln_complete.symm.trans (hc r k l p g h)
  have hd : (Nat.rfindOpt (step n)).Dom := by
    rw [Nat.rfindOpt_dom]
    by_cases hz : HasZero g p
    · obtain ⟨m,hm⟩ := hy.mpr hz
      exact ⟨m,1,by simp [step,hm]⟩
    · obtain ⟨m,hm⟩ := hn.mpr hz
      have ht : test n m ≠ true := fun ht => hz (hy.mp ⟨m,ht⟩)
      exact ⟨m,0,by simp [step,hm,ht]⟩
  obtain ⟨a,ha⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨m,hm⟩ := Nat.rfindOpt_spec ha
  rw [hq]
  change ∃ b : Bool, b.toNat ∈ Nat.rfindOpt (step n) ∧ (b = true ↔ HasZero g p)
  change step n m = some a at hm
  unfold step at hm
  split at hm
  · rename_i ht
    have e := Option.some.inj hm
    subst a
    exact ⟨true, ha, iff_of_true rfl (hy.mp ⟨m,ht⟩)⟩
  · split at hm
    · rename_i ht
      have e := Option.some.inj hm
      subst a
      exact ⟨false, ha, iff_of_false Bool.false_ne_true (hn.mp ⟨m,ht⟩)⟩
    · contradiction

end OMA.R_mo_81906_R1
