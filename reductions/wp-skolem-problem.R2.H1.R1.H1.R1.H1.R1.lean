import OMAReductions.R_wp_skolem_problem_R2_H1_R1_H1_R1
import Mathlib

/-!
考虑全局和各有限处的凸对数体积。对方差为 12 的轮廓，比较第二列
的权重从 -5 变为 0 前后的二列体积。下面证明这个差的最佳一致下界
存在，并给出其上界。轮廓由有限支撑的实向量和局部置换表示。
-/
open NumberField Height IsDedekindDomain Module Real Matrix Filter Function
open scoped NNReal
namespace OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1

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

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], exp (-5) ≤ (optimalVolumeGain K).exists.choose

def H2 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], (3 ^ 5 : ℝ)⁻¹ < (optimalVolumeGain K).exists.choose →
  let d := finrank ℚ K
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

theorem main : H1 → H2 → OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1.H1 := by
  intro lo upper K fk nk
  have h : (3 ^ 5 : ℝ)⁻¹ < exp (-5) := by
    rw [exp_neg, inv_lt_inv₀ (by norm_num) (exp_pos _)]
    have e := pow_lt_pow_left₀ Real.exp_one_lt_three (exp_pos _).le (by decide : (5 : ℕ) ≠ 0)
    rw [Real.exp_one_pow] at e
    simpa using e
  exact @upper K fk nk (h.trans_le (lo K))

end OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1
