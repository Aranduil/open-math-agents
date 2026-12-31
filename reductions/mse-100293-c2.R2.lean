import OMAStatements.S_mse_100293_c2

-- Reduction mse-100293-c2.R2
-- Credit: @Dirac-sea1
-- Source: https://math.stackexchange.com/questions/100293/tiling-with-polyominos
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6033ae6a187ed782217bde2043619c60083a1b9b/statements/mse-100293-c2.lean
-- Original formalization credited to @Genbox. Apache-2.0.
--
-- Two residual problems concerning aperiodic P. Neither is assumed solved.
-- The proof here handles a fixed contact by pairing directed chains, obtains
-- a finite obstruction to two choices per side by compactness, and upgrades
-- sparse defects to an exact cover even when the patch can change with scale.
-- The R1 periodic and finite-menu lemmas are credited separately below.

open OMA.S_mse_100293_c2 Finset Relation Function

namespace OMA.R_mse_100293_c2_R2

/-- Exact binary case. A mark at x records the quarter-turn index and the
original cell of P carried to x. The displayed coherence rule uses every
cell of that copy. Across the side a,b record the relative rotation and
the intrinsic cell of the neighbor, determining its full relative pose.
Every side sees precisely two possibilities. Seek an adjacent dimer. -/
def H1 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P → TilesBy P Set.univ →
    (¬ ∃ (T : Set (Finset (ℤ × ℤ))) (v : ℤ × ℤ), v ≠ 0 ∧ (∀ A ∈ T, IsCopy P A) ∧
      (∀ x, ∃! A, A ∈ T ∧ x ∈ A) ∧ (∀ A ∈ T, A.image (· + v) ∈ T)) →
    (∃ f : (ℤ × ℤ) → Fin 4 × ↥P,
      (∀ x, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) ∧
      ∀ a ∈ P, ∀ b ∉ P, Adj a b →
        (∀ S : Finset (ℤ × ℤ), ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card ≤ 2) ∧
        ∃ S : Finset (ℤ × ℤ), ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card = 2) →
    ∃ A B : Finset (ℤ × ℤ), IsCopy P A ∧ IsCopy P B ∧ Disjoint A B ∧
      (∃ x ∈ A, ∃ y ∈ B, Adj x y) ∧ TilesBy (A ∪ B) Set.univ

/-- High ambiguity, with finite tests. All finite windows admit exact local
covers, each proposed period fails on some window, and on some window even
two choices per side are impossible. The marking test only reads W and
finitely many offsets of W. Find bounded-area patches giving arbitrarily
accurate covers of large squares. Both gaps and overlaps count as defects.
The patch, positions and even the number of constituents may change. -/
def H2 : Prop :=
  ∀ P : Finset (ℤ × ℤ), IsPolyomino P →
    (∀ W : Finset (ℤ × ℤ), ∃ T : Finset (Finset (ℤ × ℤ)), (∀ A ∈ T, IsCopy P A) ∧
      ∀ x ∈ W, ∃! A, A ∈ T ∧ x ∈ A) →
    (∀ v : ℤ × ℤ, v ≠ 0 → ∃ W : Finset (ℤ × ℤ), ¬ ∃ T : Finset (Finset (ℤ × ℤ)),
      (∀ A ∈ T, IsCopy P A) ∧ (∀ x ∈ W, ∃! A, A ∈ T ∧ x ∈ A) ∧
      (∀ x ∈ W, x + v ∈ W → ∀ A ∈ T, x ∈ A → A.image (· + v) ∈ T)) →
    (∃ W : Finset (ℤ × ℤ), ¬ ∃ f : (ℤ × ℤ) → Fin 4 × ↥P,
      (∀ x ∈ W, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) ∧
      ∀ a ∈ P, ∀ b ∉ P, Adj a b → ∀ S : Finset (ℤ × ℤ), S ⊆ W →
        ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card ≤ 2) →
    ∃ B : ℕ, ∀ r : ℕ, 0 < r → ∃ n : ℕ, r ≤ n ∧
      ∃ (Q : Finset (ℤ × ℤ)) (T : Finset (Finset (ℤ × ℤ))), IsPolyomino Q ∧
        P.card < Q.card ∧ Q.card ≤ B ∧ TilesBy P ↑Q ∧ (∀ A ∈ T, IsCopy Q A) ∧
        r * ((Finset.Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ), (n : ℤ))).filter
          (fun x => (T.filter (fun A => x ∈ A)).card ≠ 1)).card < n * n

-- BEGIN REUSED LEMMAS. Credit: @minimumnz, Apache-2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6033ae6a187ed782217bde2043619c60083a1b9b/reductions/mse-100293-c2.R1.lean
-- The PolyPatch block below is reproduced under this reduction's namespace.
-- It uses the periodic insight in the source discussion and strip cutting
-- as in https://users.utu.fi/jkari/wp-content/uploads/sites/1251/2023/09/lecture-11.pdf .
namespace PolyPatch

/-! ### Paths in the cell graph -/

lemma adj_shift {a b : (ℤ × ℤ)} (h : Adj a b) (v : (ℤ × ℤ)) : Adj (a + v) (b + v) := by
  simpa [Adj] using h

lemma adj_iter {a b : (ℤ × ℤ)} (h : Adj a b) (k : ℕ) :
    Adj (rot90^[k] a) (rot90^[k] b) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    change |-(rot90^[k] a).2 - -(rot90^[k] b).2| +
      |(rot90^[k] a).1 - (rot90^[k] b).1| = 1
    rw [neg_sub_neg, abs_sub_comm, add_comm]
    exact ih

lemma copy_shift {P A : (Finset (ℤ × ℤ))} (h : IsCopy P A) (v : (ℤ × ℤ)) :
    IsCopy P (A.image (· + v)) := by
  obtain ⟨k, u, rfl⟩ := h
  exact ⟨k, u + v, by simp [image_image, Function.comp_def, add_assoc]⟩

lemma copy_poly {P A : (Finset (ℤ × ℤ))} (h : IsPolyomino P) (ha : IsCopy P A) :
    IsPolyomino A := by
  obtain ⟨k, v, rfl⟩ := ha
  let f := fun c : (ℤ × ℤ) => rot90^[k] c + v
  refine ⟨h.1.image f, ?_⟩
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  refine ReflTransGen.lift (p := fun c d => c ∈ P.image f ∧ d ∈ P.image f ∧ Adj c d)
    f ?_ x y (h.2 x hx y hy)
  exact fun c d hcd =>
    ⟨mem_image_of_mem f hcd.1, mem_image_of_mem f hcd.2.1, adj_shift (adj_iter hcd.2.2 k) v⟩

lemma paths_mono {A B : (Finset (ℤ × ℤ))} (h : IsPolyomino A) (sub : A ⊆ B)
    {a b : (ℤ × ℤ)} (ha : a ∈ A) (hb : b ∈ A) :
    ReflTransGen (fun c d => c ∈ B ∧ d ∈ B ∧ Adj c d) a b :=
  ReflTransGen.mono (fun _ _ hcd => ⟨sub hcd.1, sub hcd.2.1, hcd.2.2⟩)
    a b (h.2 a ha b hb)

lemma join {A B : (Finset (ℤ × ℤ))} (hA : IsPolyomino A) (hB : IsPolyomino B)
    {a b : (ℤ × ℤ)} (ha : a ∈ A) (hb : b ∈ B) (h : Adj a b) : IsPolyomino (A ∪ B) := by
  have i : A ⊆ A ∪ B := subset_union_left
  have j : B ⊆ A ∪ B := subset_union_right
  have h' : Adj b a := by simpa [Adj, abs_sub_comm] using h
  refine ⟨⟨a, i ha⟩, ?_⟩
  intro x hx y hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact paths_mono hA i hx hy
  · exact ((paths_mono hA i hx ha).tail ⟨i ha, j hb, h⟩).trans (paths_mono hB j hb hy)
  · exact ((paths_mono hB j hx hb).tail ⟨j hb, i ha, h'⟩).trans (paths_mono hA i ha hy)
  · exact paths_mono hB j hx hy

lemma all_line {p : ℤ → Prop} {a : ℤ} (ha : p a)
    (succ : ∀ i, p i → p (i + 1)) (pred : ∀ i, p i → p (i - 1)) (b : ℤ) : p b := by
  have aux : ∀ n : ℤ, p (a + n) := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa
    | succ n ih => simpa only [add_assoc] using succ _ ih
    | pred n ih => simpa only [add_sub_assoc] using pred _ ih
  simpa using aux (b - a)

lemma all_cells {p : (ℤ × ℤ) → Prop} {a : (ℤ × ℤ)} (ha : p a)
    (step : ∀ x y, p x → Adj x y → p y) (b : (ℤ × ℤ)) : p b := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  have h : p (b₁, a₂) := by
    refine all_line (p := fun t => p (t, a₂)) ha ?_ ?_ b₁
    · exact fun i hi => step _ _ hi (by simp [Adj])
    · exact fun i hi => step _ _ hi (by simp [Adj])
  refine all_line (p := fun t => p (b₁, t)) h ?_ ?_ b₂
  · exact fun i hi => step _ _ hi (by simp [Adj])
  · exact fun i hi => step _ _ hi (by simp [Adj])

/-! ### The finite alphabet of tiles viewed from a marked cell

At x, store the set of offsets of all the other cells of its tile, including offset zero.
The consistency law says that re-marking a tile merely changes its origin. -/

lemma mark {P : (Finset (ℤ × ℤ))} {T : Set (Finset (ℤ × ℤ))} {v : (ℤ × ℤ)}
    (ct : ∀ A ∈ T, IsCopy P A) (exactly : ∀ c, ∃! A, A ∈ T ∧ c ∈ A)
    (per : ∀ A ∈ T, A.image (· + v) ∈ T) :
    ∃ u : (ℤ × ℤ) → (Finset (ℤ × ℤ)), Periodic u v ∧ (∀ x, 0 ∈ u x) ∧ (∀ x, IsCopy P (u x)) ∧
      (∀ x, ∀ r ∈ u x, ∀ z, z ∈ u (x + r) ↔ r + z ∈ u x) := by
  unfold ExistsUnique at exactly
  choose t ht uniq using exactly
  let u := fun x => (t x).image (· + -x)
  have mem (x r) : r ∈ u x ↔ r + x ∈ t x := by
    constructor
    · intro hr
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
      simpa using ha
    · intro hr
      exact mem_image.mpr ⟨_, hr, by simp⟩
  refine ⟨u, ?_, fun x => (mem x 0).2 (by simpa using (ht x).2),
    fun x => copy_shift (ct _ (ht x).1) (-x), ?_⟩
  · intro x
    have e : (t x).image (· + v) = t (x + v) :=
      uniq _ _ ⟨per _ (ht x).1, mem_image_of_mem _ (ht x).2⟩
    dsimp [u]
    rw [← e, image_image]
    simp [Function.comp_def, add_assoc]
  · intro x r hr z
    have e : t x = t (x + r) :=
      uniq _ _ ⟨(ht x).1, by rw [add_comm]; exact (mem x r).mp hr⟩
    rw [mem, mem, ← e, show z + (x + r) = r + z + x by abel]

lemma finite_marks (P : (Finset (ℤ × ℤ))) :
    ∃ D : (Finset (ℤ × ℤ)), ∀ A : (Finset (ℤ × ℤ)), 0 ∈ A → IsCopy P A → A ⊆ D := by
  let f := fun k : ℕ => fun p : (ℤ × ℤ) × (ℤ × ℤ) => rot90^[k] p.1 - rot90^[k] p.2
  refine ⟨(range 4).biUnion fun k => (P ×ˢ P).image (f k), ?_⟩
  rintro A ha ⟨k, v, rfl⟩ r hr
  obtain ⟨x, hx, ex⟩ := mem_image.mp hr
  obtain ⟨y, hy, ey⟩ := mem_image.mp ha
  refine mem_biUnion.mpr ⟨k % 4, mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  refine mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, ?_⟩
  have per (c : (ℤ × ℤ)) : IsPeriodicPt rot90 4 c := by
    change rot90 (rot90 (rot90 (rot90 c))) = c
    simp [rot90]
  dsimp [f]
  rw [(per x).iterate_mod_apply, (per y).iterate_mod_apply, ← ex]
  exact sub_eq_iff_eq_add.mpr (by rw [add_assoc, add_comm v, ey, add_zero])

lemma cell_spec (u : (ℤ × ℤ) → (Finset (ℤ × ℤ))) (x z : (ℤ × ℤ)) :
    z ∈ (u x).image (x + ·) ↔ z - x ∈ u x := by
  constructor
  · intro hz
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    simpa using hr
  · intro hz
    exact mem_image.mpr ⟨_, hz, by abel⟩

lemma offset_copy {P A : (Finset (ℤ × ℤ))} (ha : IsCopy P A) (x : (ℤ × ℤ)) :
    IsCopy P (A.image (x + ·)) := by
  simpa only [add_comm x] using copy_shift ha x

lemma tile_eq {u : (ℤ × ℤ) → (Finset (ℤ × ℤ))}
    (co : ∀ x, ∀ r ∈ u x, ∀ z, z ∈ u (x + r) ↔ r + z ∈ u x)
    {x y : (ℤ × ℤ)} (hy : y ∈ (u x).image (x + ·)) :
    (u x).image (x + ·) = (u y).image (y + ·) := by
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
  ext z
  rw [cell_spec, cell_spec, co _ _ hr, show r + (z - (x + r)) = z - x by abel]

lemma saturated_cover {P Q : (Finset (ℤ × ℤ))} {u : (ℤ × ℤ) → (Finset (ℤ × ℤ))}
    (zero : ∀ x, 0 ∈ u x) (cp : ∀ x, IsCopy P (u x))
    (co : ∀ x, ∀ r ∈ u x, ∀ z, z ∈ u (x + r) ↔ r + z ∈ u x)
    (sat : ∀ x ∈ Q, ∀ r ∈ u x, x + r ∈ Q) : TilesBy P ↑Q := by
  refine ⟨(fun x => (u x).image (x + ·)) '' (Q : Set (ℤ × ℤ)), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨offset_copy (cp x) x, ?_⟩
    intro z hz
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    exact sat _ hx _ hr
  · intro x hx
    refine ⟨_, ⟨⟨x, hx, rfl⟩, (cell_spec u x x).mpr (by simpa using zero x)⟩, ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, h⟩
    exact tile_eq co h

/-! ### Cutting a periodic strip along two identical seams

Use integral linear forms. No assumption that the first period is primitive, horizontal,
or parallel to an edge of any tile is needed. -/

lemma mul_injective {m : ℤ} (hm : 0 < m) {x y : (ℤ × ℤ)} (h : m • x = m • y) : x = y := by
  apply Prod.ext
  · exact mul_left_cancel₀ hm.ne' (by simpa [zsmul_eq_mul] using congrArg Prod.fst h :
      m * x.1 = m * y.1)
  · exact mul_left_cancel₀ hm.ne' (by simpa [zsmul_eq_mul] using congrArg Prod.snd h :
      m * x.2 = m * y.2)

lemma frame (v : (ℤ × ℤ)) (hv : v ≠ 0) :
    ∃ (F G : (ℤ × ℤ) →+ ℤ) (w : (ℤ × ℤ)) (m : ℤ), 0 < m ∧
      F v = 0 ∧ G v = m ∧ F w = m ∧
      ∀ z : (ℤ × ℤ), m • z = G z • v + F z • w := by
  let w : (ℤ × ℤ) := (-v.2, v.1)
  let F : (ℤ × ℤ) →+ ℤ :=
    { toFun := fun z => -v.2 * z.1 + v.1 * z.2
      map_zero' := by simp
      map_add' := by intro x y; simp; ring }
  let G : (ℤ × ℤ) →+ ℤ :=
    { toFun := fun z => v.1 * z.1 + v.2 * z.2
      map_zero' := by simp
      map_add' := by intro x y; simp; ring }
  refine ⟨F, G, w, v.1 * v.1 + v.2 * v.2, ?_, ?_, rfl, ?_, ?_⟩
  · by_cases h : v.1 = 0
    · have h' : v.2 ≠ 0 := fun hh => hv (Prod.ext h hh)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h')
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  · simp [F, mul_comm]
  · simp [F, w, add_comm]
  · intro z
    ext <;> simp [G, F, w, zsmul_eq_mul] <;> ring

lemma small_band {F G : (ℤ × ℤ) →+ ℤ} {v w : (ℤ × ℤ)} {m : ℤ} (hm : 0 < m)
    (decomp : ∀ z : (ℤ × ℤ), m • z = G z • v + F z • w) (R : ℤ) :
    {z : (ℤ × ℤ) | |F z| ≤ R ∧ 0 ≤ G z ∧ G z < m}.Finite := by
  refine Set.Finite.of_injOn (f := fun z => (F z, G z)) ?_ ?_
    ((Set.finite_Icc (-R) R).prod (Set.finite_Icc 0 m))
  · exact fun z hz => ⟨abs_le.mp hz.1, hz.2.1, hz.2.2.le⟩
  · intro x _ y _ h
    have ex : F x = F y := congrArg Prod.fst h
    have ey : G x = G y := congrArg Prod.snd h
    exact mul_injective hm (by rw [decomp x, decomp y, ex, ey])

lemma reduce_height (G : (ℤ × ℤ) →+ ℤ) (v : (ℤ × ℤ)) (x : (ℤ × ℤ)) :
    G (x - (G x / G v) • v) = G x % G v := by
  rw [map_sub, map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm, Int.emod_def]

lemma two_seams {F G : (ℤ × ℤ) →+ ℤ} {v w : (ℤ × ℤ)} {m R : ℤ}
    (hm : 0 < m) (fv : F v = 0) (gv : G v = m) (fw : F w = m)
    (decomp : ∀ z : (ℤ × ℤ), m • z = G z • v + F z • w)
    (hR : 0 ≤ R) {D : (Finset (ℤ × ℤ))} {u : (ℤ × ℤ) → (Finset (ℤ × ℤ))}
    (hu : Periodic u v) (bounded : ∀ x, u x ⊆ D) :
    ∃ (X : (ℤ × ℤ)) (J : ℤ), 0 < J ∧ R < F (J • w) ∧
      ∀ x : (ℤ × ℤ), |F x| ≤ R → u (x + J • w + X) = u (x + X) := by
  let band := {z : (ℤ × ℤ) | |F z| ≤ R ∧ 0 ≤ G z ∧ G z < m}
  let _ : Fintype ↥band := (small_band hm decomp R).fintype
  let step := fun n : ℕ => (n : ℤ) * (R + 1)
  let prof := fun (n : ℕ) (z : ↥band) =>
    (⟨u (z.val + step n • w), mem_powerset.mpr (bounded _)⟩ : ↥D.powerset)
  obtain ⟨n, l, hl, he⟩ : ∃ n l : ℕ, n < l ∧ prof l = prof n := by
    obtain ⟨a, b, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite prof
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a, b, h, eq.symm⟩
    · exact ⟨b, a, h, eq⟩
  let J := step l - step n
  have big : R < J := by
    have ge : (1 : ℤ) ≤ (l : ℤ) - n := by omega
    have h := mul_le_mul_of_nonneg_right ge (show 0 ≤ R + 1 by omega)
    dsimp [J, step]
    rw [sub_mul, one_mul] at h
    omega
  refine ⟨step n • w, J, lt_of_le_of_lt hR big, ?_, ?_⟩
  · rw [map_zsmul, zsmul_eq_mul, Int.cast_id, fw]
    exact big.trans_le (le_mul_of_one_le_right (by omega) (by omega))
  intro x hx
  let q := G x / G v
  have zx : x - q • v ∈ band := by
    have lo := Int.emod_nonneg (G x) (show G v ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos (G x) (show 0 < G v by omega)
    show |F (x - q • v)| ≤ R ∧ 0 ≤ G (x - q • v) ∧ G (x - q • v) < m
    refine ⟨by simpa only [map_sub, map_zsmul, fv, smul_zero, sub_zero] using hx, ?_⟩
    dsimp [q]
    rw [reduce_height]
    exact ⟨lo, hi.trans_eq gv⟩
  have e : u (x - q • v + step l • w) = u (x - q • v + step n • w) :=
    congrArg Subtype.val (congrFun he ⟨_, zx⟩)
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub, (hu.zsmul q).sub_eq,
      (hu.zsmul q).sub_eq] at e
  rw [add_assoc, ← add_zsmul, show J + step n = step l by exact sub_add_cancel _ _]
  exact e

/-- Repeat a strip. Its profile on a collar is wide enough to check every local rule. -/
lemma wrap {P : (Finset (ℤ × ℤ))} {S : (ℤ × ℤ) → (Finset (ℤ × ℤ))} {F : (ℤ × ℤ) →+ ℤ} {v W : (ℤ × ℤ)}
    {R : ℤ} (hR : 0 ≤ R) (width : R < F W) (fv : F v = 0)
    (per : Periodic S v)
    (zero : ∀ x, 0 ∈ S x) (cp : ∀ x, IsCopy P (S x))
    (co : ∀ x, ∀ r ∈ S x, ∀ z, z ∈ S (x + r) ↔ r + z ∈ S x)
    (bd : ∀ x, ∀ r ∈ S x, |F r| ≤ R)
    (seam : ∀ x, |F x| ≤ R → S (x + W) = S x) :
    ∃ U : (ℤ × ℤ) → (Finset (ℤ × ℤ)), Periodic U v ∧ Periodic U W ∧
      (∀ x, 0 ∈ U x) ∧ (∀ x, IsCopy P (U x)) ∧
      (∀ x, ∀ r ∈ U x, ∀ z, z ∈ U (x + r) ↔ r + z ∈ U x) := by
  have pos := lt_of_le_of_lt hR width
  let t := fun x => F x / F W
  let U := fun x => S (x - t x • W)
  have pw : Periodic U W := by
    intro x
    have e : t (x + W) = t x + 1 := by
      dsimp [t]
      rw [map_add]
      simpa using Int.add_mul_ediv_right (F x) 1 pos.ne'
    dsimp [U]
    rw [e, add_zsmul, one_zsmul, add_sub_add_right_eq_sub]
  have inside (x) (l : 0 ≤ F x) (h : F x < F W) : U x = S x := by
    simp [U, t, Int.ediv_eq_zero_of_lt l h]
  have collar (x) (l : -R ≤ F x) (h : F x < F W + R) : U x = S x := by
    by_cases hl : F x < 0
    · rw [← pw x, inside (x + W) (by rw [map_add]; omega) (by rw [map_add]; omega)]
      exact seam x (abs_le.mpr ⟨l, by omega⟩)
    by_cases hh : F x < F W
    · exact inside x (le_of_not_gt hl) hh
    have he := seam (x - W) (by rw [map_sub, abs_le]; omega)
    rw [sub_add_cancel] at he
    rw [← pw.sub_eq x, inside (x - W) (by rw [map_sub]; omega) (by rw [map_sub]; omega)]
    exact he.symm
  refine ⟨U, ?_, pw, fun x => zero _, fun x => cp _, ?_⟩
  · intro x
    have e : t (x + v) = t x := by simp [t, fv]
    dsimp [U]
    rw [e, ← sub_add_eq_add_sub, per]
  · intro x r hr z
    have hr' := abs_le.mp (bd (x - t x • W) r hr)
    have h0 : 0 ≤ F (x - t x • W) ∧ F (x - t x • W) < F W := by
      dsimp [t]
      rw [reduce_height]
      exact ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
    rw [← (pw.zsmul (t x)).sub_eq (x + r), ← sub_add_eq_add_sub]
    rw [collar _ (by rw [map_add]; omega) (by rw [map_add]; omega)]
    exact co _ _ hr _

lemma bound (D : (Finset (ℤ × ℤ))) (f : (ℤ × ℤ) → ℤ) :
    ∃ R : ℤ, 0 ≤ R ∧ ∀ x ∈ D, f x ≤ R := by
  obtain ⟨b, hb⟩ := (D.finite_toSet.image f).bddAbove
  exact ⟨max 0 b, le_max_left _ _, fun x hx =>
    le_trans (hb ⟨x, hx, rfl⟩) (le_max_right _ _)⟩

/-- One translational period suffices to get a (possibly different) tiling with a square
lattice of periods. In marked form, the two local axioms specify an exact cover. -/
theorem pump {P : (Finset (ℤ × ℤ))} {v : (ℤ × ℤ)} (hv : v ≠ 0) {u : (ℤ × ℤ) → (Finset (ℤ × ℤ))}
    (hu : Periodic u v) (zero : ∀ x, 0 ∈ u x) (cp : ∀ x, IsCopy P (u x))
    (co : ∀ x, ∀ r ∈ u x, ∀ z, z ∈ u (x + r) ↔ r + z ∈ u x) :
    ∃ (M : ℤ) (U : (ℤ × ℤ) → (Finset (ℤ × ℤ))), 0 < M ∧ (∀ z : (ℤ × ℤ), Periodic U (M • z)) ∧
      (∀ x, 0 ∈ U x) ∧ (∀ x, IsCopy P (U x)) ∧
      (∀ x, ∀ r ∈ U x, ∀ z, z ∈ U (x + r) ↔ r + z ∈ U x) := by
  obtain ⟨F, G, w, m, hm, fv, gv, fw, dec⟩ := frame v hv
  obtain ⟨D, hD⟩ := finite_marks P
  obtain ⟨R, hR, bd⟩ := bound D (fun z => |F z|)
  have incl (x) := hD _ (zero x) (cp x)
  obtain ⟨X, J, hJ, width, seam⟩ := two_seams hm fv gv fw dec hR hu incl
  let S := fun x => u (x + X)
  have ps : Periodic S v := by
    intro x
    dsimp [S]
    rw [add_right_comm, hu]
  have cs : ∀ x, ∀ r ∈ S x, ∀ z, z ∈ S (x + r) ↔ r + z ∈ S x := by
    intro x r hr z
    dsimp [S]
    rw [add_right_comm x r X]
    exact co _ _ hr _
  obtain ⟨U, pv, pw, zU, cU, rU⟩ := wrap hR width fv ps
    (fun x => zero _) (fun x => cp _) cs (fun x r hr => bd r (incl (x + X) hr)) seam
  refine ⟨J * m, U, mul_pos hJ hm, ?_, zU, cU, rU⟩
  intro z
  rw [mul_smul, dec, smul_add, smul_comm J (F z)]
  exact (pv.zsmul (G z) |>.zsmul J).add_period (pw.zsmul (F z))

/-! ### Whole tiles in the quotient

Equal residues have equal markings. Even for a short period, two cells of *one*
tile cannot have equal residues. Otherwise a nonzero shift would preserve a finite set. -/

lemma translate_le {A : (Finset (ℤ × ℤ))} (hn : A.Nonempty) {v : (ℤ × ℤ)}
    (h : ∀ z ∈ A, z + v ∈ A) : v.1 ≤ 0 ∧ v.2 ≤ 0 := by
  obtain ⟨x, hx, mx⟩ := exists_max_image A Prod.fst hn
  obtain ⟨y, hy, my⟩ := exists_max_image A Prod.snd hn
  have fx := mx _ (h x hx)
  have fy := my _ (h y hy)
  simp only [Prod.fst_add, Prod.snd_add] at fx fy
  omega

lemma rigid {u : (ℤ × ℤ) → (Finset (ℤ × ℤ))}
    (co : ∀ x, ∀ r ∈ u x, ∀ z, z ∈ u (x + r) ↔ r + z ∈ u x)
    {x r s : (ℤ × ℤ)} (hr : r ∈ u x) (hs : s ∈ u x)
    (e : u (x + r) = u (x + s)) : r = s := by
  have aux (a b : (ℤ × ℤ)) (ha : a ∈ u x) (hb : b ∈ u x)
      (eq : u (x + a) = u (x + b)) :
      (a - b).1 ≤ 0 ∧ (a - b).2 ≤ 0 := by
    apply translate_le ⟨a, ha⟩
    intro z hz
    rw [show z + (a - b) = a + (z - b) by abel, ← co _ _ ha, eq, co _ _ hb]
    simpa using hz
  have h := aux _ _ hr hs e
  have h' := aux _ _ hs hr e.symm
  simp only [Prod.fst_sub, Prod.snd_sub] at h h'
  exact Prod.ext (by omega) (by omega)

lemma whole_tile {α : Type} {u : (ℤ × ℤ) → (Finset (ℤ × ℤ))} {p : (ℤ × ℤ) → α} {P : (Finset (ℤ × ℤ))}
    (poly : IsPolyomino P) (cp : ∀ x, IsCopy P (u x))
    (co : ∀ x, ∀ r ∈ u x, ∀ z, z ∈ u (x + r) ↔ r + z ∈ u x)
    (per : ∀ x y, p x = p y → u x = u y) (x : (ℤ × ℤ)) :
    let A := (u x).image (x + ·)
    IsPolyomino A ∧ Set.InjOn p ↑A ∧ (∀ a ∈ A, ∀ r ∈ u a, a + r ∈ A) := by
  refine ⟨copy_poly poly (offset_copy (cp x) x), ?_, ?_⟩
  · intro y hy z hz e
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    exact congrArg (x + ·) (rigid co hr hs (per _ _ e))
  · intro y hy r hr
    rw [tile_eq co hy]
    exact mem_image_of_mem _ hr

lemma fresh_tile {α : Type} {u : (ℤ × ℤ) → (Finset (ℤ × ℤ))} {p : (ℤ × ℤ) → α}
    (zero : ∀ x, 0 ∈ u x)
    (co : ∀ x, ∀ r ∈ u x, ∀ z, z ∈ u (x + r) ↔ r + z ∈ u x)
    (per : ∀ x y, p x = p y → u x = u y)
    (add : ∀ x y, p x = p y → ∀ d, p (x + d) = p (y + d))
    {Q : (Finset (ℤ × ℤ))} (sat : ∀ a ∈ Q, ∀ r ∈ u a, a + r ∈ Q)
    {c : (ℤ × ℤ)} (fresh : ∀ y ∈ Q, p y ≠ p c)
    {y z : (ℤ × ℤ)} (hy : y ∈ Q) (hz : z ∈ (u c).image (c + ·)) : p y ≠ p z := by
  intro e
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
  have neg : -r ∈ u y := by
    rw [per _ _ e, co _ _ hr, add_neg_cancel]
    exact zero c
  exact fresh _ (sat _ hy _ neg) (by simpa using add _ _ e (-r))

lemma grow {α : Type} {u : (ℤ × ℤ) → (Finset (ℤ × ℤ))} {p : (ℤ × ℤ) → α} {P : (Finset (ℤ × ℤ))}
    (poly : IsPolyomino P) (zero : ∀ x, 0 ∈ u x) (cp : ∀ x, IsCopy P (u x))
    (co : ∀ x, ∀ r ∈ u x, ∀ z, z ∈ u (x + r) ↔ r + z ∈ u x)
    (per : ∀ x y, p x = p y → u x = u y)
    (add : ∀ x y, p x = p y → ∀ d, p (x + d) = p (y + d))
    {Q : (Finset (ℤ × ℤ))} (hQ : IsPolyomino Q) (inj : Set.InjOn p ↑Q)
    (sat : ∀ a ∈ Q, ∀ r ∈ u a, a + r ∈ Q)
    {a c : (ℤ × ℤ)} (ha : a ∈ Q) (edge : Adj a c) (fresh : ∀ y ∈ Q, p y ≠ p c) :
    ∃ R : (Finset (ℤ × ℤ)), Q.card < R.card ∧ IsPolyomino R ∧ Set.InjOn p ↑R ∧
      (∀ a ∈ R, ∀ r ∈ u a, a + r ∈ R) := by
  let A := (u c).image (c + ·)
  obtain ⟨hA, injA, satA⟩ := whole_tile poly cp co per c
  have hc : c ∈ A := (cell_spec u c c).mpr (by simpa using zero c)
  have sep {y z : (ℤ × ℤ)} (hy : y ∈ Q) (hz : z ∈ A) : p y ≠ p z :=
    fresh_tile zero co per add sat fresh hy hz
  refine ⟨Q ∪ A, ?_, join hQ hA ha hc edge, ?_, ?_⟩
  · exact card_lt_card ((ssubset_iff_of_subset subset_union_left).mpr
      ⟨c, mem_union_right _ hc, fun h => fresh c h rfl⟩)
  · intro x hx y hy e
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact inj hx hy e
    · exact (sep hx hy e).elim
    · exact (sep hy hx e.symm).elim
    · exact injA hx hy e
  · intro x hx r hr
    rcases mem_union.mp hx with hx|hx
    · exact mem_union_left _ (sat x hx r hr)
    · exact mem_union_right _ (satA x hx r hr)

/-- A connected union of whole tiles representing each class exactly once.
The quotient can be any finite translation congruence that preserves the markings. -/
theorem transversal {α : Type} {u : (ℤ × ℤ) → (Finset (ℤ × ℤ))} {p : (ℤ × ℤ) → α} {P : (Finset (ℤ × ℤ))}
    (poly : IsPolyomino P) (zero : ∀ x, 0 ∈ u x) (cp : ∀ x, IsCopy P (u x))
    (co : ∀ x, ∀ r ∈ u x, ∀ z, z ∈ u (x + r) ↔ r + z ∈ u x)
    (per : ∀ x y, p x = p y → u x = u y)
    (add : ∀ x y, p x = p y → ∀ d, p (x + d) = p (y + d))
    (fin : (Set.range p).Finite) :
    ∃ Q : (Finset (ℤ × ℤ)), IsPolyomino Q ∧ TilesBy P ↑Q ∧ Set.InjOn p ↑Q ∧
      (∀ x, ∃ a ∈ Q, p a = p x) := by
  classical
  let good := fun n : ℕ => ∃ Q : (Finset (ℤ × ℤ)), Q.card = n ∧ IsPolyomino Q ∧
    Set.InjOn p ↑Q ∧ (∀ a ∈ Q, ∀ r ∈ u a, a + r ∈ Q)
  let N := fin.toFinset.card
  have le {Q : (Finset (ℤ × ℤ))} (inj : Set.InjOn p ↑Q) : Q.card ≤ N := by
    apply card_le_card_of_injOn p _ inj
    exact fun x _ => fin.mem_toFinset.mpr ⟨x, rfl⟩
  let A := (u 0).image (0 + ·)
  have start : good A.card := ⟨A, rfl, whole_tile poly cp co per 0⟩
  have hle : A.card ≤ N := le (whole_tile poly cp co per 0).2.1
  obtain ⟨Q, hcard, hQ, inj, sat⟩ := Nat.findGreatest_spec (P := good) hle start
  refine ⟨Q, hQ, saturated_cover zero cp co sat, inj, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hQ.1
  intro b
  refine all_cells (p := fun x => ∃ a ∈ Q, p a = p x) (a := x₀)
    ⟨x₀, hx₀, rfl⟩ ?_ b
  rintro x y ⟨a, ha, e⟩ edge
  let c := a + (y - x)
  have ec : p c = p y := by simpa [c] using add _ _ e (y - x)
  have h : Adj a c := by
    have hh := adj_shift edge (a - x)
    rw [show x + (a - x) = a by abel, show y + (a - x) = c by dsimp [c]; abel] at hh
    exact hh
  by_contra miss
  have fresh (z) (hz : z ∈ Q) (ez : p z = p c) : False := miss ⟨z, hz, ez.trans ec⟩
  obtain ⟨R, big, hR, iR, sR⟩ := grow poly zero cp co per add hQ inj sat ha h fresh
  rw [hcard] at big
  exact Nat.findGreatest_is_greatest big (le iR) ⟨R, rfl, hR, iR, sR⟩

/-- If p indexes translation classes, the set of shifts is exactly the class of zero. -/
lemma shifts {α : Type} {p : (ℤ × ℤ) → α} {Q : (Finset (ℤ × ℤ))}
    (add : ∀ x y, p x = p y → ∀ d, p (x + d) = p (y + d))
    (inj : Set.InjOn p ↑Q) (full : ∀ x, ∃ a ∈ Q, p a = p x) :
    ∀ x, ∃! v, p v = p 0 ∧ x ∈ Q.image (· + v) := by
  intro x
  obtain ⟨a, ha, eq⟩ := full x
  have h : p (x - a) = p 0 := by simpa [sub_eq_add_neg] using add _ _ eq.symm (-a)
  refine ⟨x - a, ⟨h, mem_image.mpr ⟨a, ha, by abel⟩⟩, ?_⟩
  rintro v ⟨hv, hmem⟩
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hmem
  have hb' : p (b + v) = p b := by simpa [add_comm v] using add _ _ hv b
  rw [inj ha hb (eq.trans hb')]
  abel

lemma by_translations (Q : (Finset (ℤ × ℤ))) {f : (ℤ × ℤ) → Prop}
    (cover : ∀ x, ∃! v, f v ∧ x ∈ Q.image (· + v)) : TilesBy Q Set.univ := by
  refine ⟨(fun v => Q.image (· + v)) '' {v | f v}, ?_, ?_⟩
  · rintro _ ⟨v, _, rfl⟩
    exact ⟨⟨0, v, rfl⟩, Set.subset_univ _⟩
  · intro x _
    obtain ⟨v, ⟨hv, hx⟩, h⟩ := cover x
    refine ⟨_, ⟨⟨v, hv, rfl⟩, hx⟩, ?_⟩
    rintro _ ⟨⟨w, hw, rfl⟩, h'⟩
    rw [h w ⟨hw, h'⟩]

/-! ### Exact sizes and tiling by translations -/

lemma mod_pair (n : ℤ) (x y : (ℤ × ℤ)) :
    (x.1 % n, x.2 % n) = (y.1 % n, y.2 % n) ↔ ∃ z : (ℤ × ℤ), y = x + n • z := by
  rw [Prod.mk.injEq]
  change (x.1 ≡ y.1 [ZMOD n]) ∧ (x.2 ≡ y.2 [ZMOD n]) ↔ _
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨⟨a, ea⟩, ⟨b, eb⟩⟩
    exact ⟨(a, b), Prod.ext (by simp; omega) (by simp; omega)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z.1, by simp [zsmul_eq_mul]⟩, ⟨z.2, by simp [zsmul_eq_mul]⟩⟩

lemma mod_range {n : ℤ} (hn : 0 < n) :
    Set.range (fun x : (ℤ × ℤ) => (x.1 % n, x.2 % n)) =
      ↑(Ico 0 n ×ˢ Ico 0 n : (Finset (ℤ × ℤ))) := by
  ext y
  simp only [mem_coe, mem_product, mem_Ico]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩,
      ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact ⟨y, Prod.ext (Int.emod_eq_of_lt a b) (Int.emod_eq_of_lt c d)⟩

theorem square {P : (Finset (ℤ × ℤ))} {u : (ℤ × ℤ) → (Finset (ℤ × ℤ))} {n : ℤ} (hn : 0 < n)
    (poly : IsPolyomino P) (zero : ∀ x, 0 ∈ u x) (cp : ∀ x, IsCopy P (u x))
    (co : ∀ x, ∀ r ∈ u x, ∀ z, z ∈ u (x + r) ↔ r + z ∈ u x)
    (per : ∀ z : (ℤ × ℤ), Periodic u (n • z)) :
    ∃ Q : (Finset (ℤ × ℤ)), IsPolyomino Q ∧ Q.card = n.toNat ^ 2 ∧ TilesBy P ↑Q ∧
      (∀ x, ∃! v : (ℤ × ℤ), (∃ z : (ℤ × ℤ), v = n • z) ∧ x ∈ Q.image (· + v)) := by
  let p := fun x : (ℤ × ℤ) => (x.1 % n, x.2 % n)
  have add : ∀ x y, p x = p y → ∀ d, p (x + d) = p (y + d) := by
    intro x y e d
    obtain ⟨z, rfl⟩ := (mod_pair n _ _).mp e
    exact (mod_pair n _ _).mpr ⟨z, add_right_comm _ _ _⟩
  have eq : ∀ x y, p x = p y → u x = u y := by
    intro x y e
    obtain ⟨z, rfl⟩ := (mod_pair n _ _).mp e
    exact (per z x).symm
  have fin : (Set.range p).Finite := by rw [mod_range hn]; exact finite_toSet _
  obtain ⟨Q, hQ, hP, inj, full⟩ := transversal poly zero cp co eq add fin
  refine ⟨Q, hQ, ?_, hP, ?_⟩
  · have im : p '' ↑Q = Set.range p := by
      refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
      rintro _ ⟨x, rfl⟩
      exact full x
    rw [← coe_image, mod_range hn, coe_inj] at im
    rw [← card_image_iff.mpr inj, im, card_product, Int.card_Ico, sub_zero, sq]
  · have ker (v) : p v = p 0 ↔ ∃ z : (ℤ × ℤ), v = n • z := by
      rw [eq_comm]
      simpa only [zero_add] using mod_pair n 0 v
    exact fun x => by simpa only [ker] using shifts add inj full x

/-- The square scales of the connected patches contain a full positive progression.
Every patch is tiled by P and tiles by translations through the indicated square lattice. -/
theorem progression {P : (Finset (ℤ × ℤ))} (poly : IsPolyomino P)
    {T : Set (Finset (ℤ × ℤ))} {v : (ℤ × ℤ)} (hv : v ≠ 0)
    (ct : ∀ A ∈ T, IsCopy P A) (exactly : ∀ c, ∃! A, A ∈ T ∧ c ∈ A)
    (per : ∀ A ∈ T, A.image (· + v) ∈ T) :
    ∃ M : ℤ, 0 < M ∧ ∀ k : ℤ, 0 < k →
      ∃ Q : (Finset (ℤ × ℤ)), IsPolyomino Q ∧ Q.card = (k * M).toNat ^ 2 ∧ TilesBy P ↑Q ∧
        (∀ x, ∃! d : (ℤ × ℤ), (∃ z : (ℤ × ℤ), d = (k * M) • z) ∧ x ∈ Q.image (· + d)) := by
  obtain ⟨u, hu, zu, cu, ru⟩ := mark ct exactly per
  obtain ⟨M, U, hM, hU, zU, cU, rU⟩ := pump hv hu zu cu ru
  refine ⟨M, hM, fun k hk => square (mul_pos hk hM) poly zU cU rU ?_⟩
  intro z
  rw [mul_smul]
  exact (hU z).zsmul k

theorem periodic_growth {P : (Finset (ℤ × ℤ))} (poly : IsPolyomino P)
    {T : Set (Finset (ℤ × ℤ))} {v : (ℤ × ℤ)} (hv : v ≠ 0)
    (ct : ∀ A ∈ T, IsCopy P A) (exactly : ∀ c, ∃! A, A ∈ T ∧ c ∈ A)
    (per : ∀ A ∈ T, A.image (· + v) ∈ T) (B : ℕ) :
    ∃ Q : (Finset (ℤ × ℤ)), IsPolyomino Q ∧ B < Q.card ∧ TilesBy P ↑Q ∧ TilesBy Q Set.univ := by
  obtain ⟨M, hm, prog⟩ := progression poly hv ct exactly per
  obtain ⟨Q, polyQ, card, cover, shiftsQ⟩ := prog (B + 1) (by omega)
  refine ⟨Q, polyQ, ?_, cover, by_translations Q shiftsQ⟩
  rw [card, sq]
  have h : B < (((B : ℤ) + 1) * M).toNat := by
    have h₁ := le_mul_of_one_le_right (show (0 : ℤ) ≤ B + 1 by omega) (show 1 ≤ M by omega)
    omega
  exact h.trans_le (le_mul_of_one_le_right (Nat.zero_le _) (by omega))

/-! ### From finite windows to a tiling

Whole copies may protrude beyond the window W. Only its cells need unique coverage.
To test a candidate period v, compare placements whenever both marked cells lie in W.
Taking v = 0 drops the period requirement. -/

lemma small_options (P : (Finset (ℤ × ℤ))) :
    ∃ D : (ℤ × ℤ) → Finset (Finset (ℤ × ℤ)), ∀ x A, x ∈ A → IsCopy P A → A ∈ D x := by
  obtain ⟨D, hD⟩ := finite_marks P
  refine ⟨fun x => (D.image (x + ·)).powerset, ?_⟩
  intro x A hx cp
  have inz : 0 ∈ A.image (· + -x) := mem_image.mpr ⟨x, hx, add_neg_cancel x⟩
  have sub := hD _ inz (copy_shift cp (-x))
  apply mem_powerset.mpr
  intro z hz
  exact mem_image.mpr ⟨_, sub (mem_image_of_mem _ hz), by abel⟩

/-- Compactness with any allowed class of copies and an optional period.
We select the actual tile at a cell, so consistency only needs tests on pairs. -/
theorem patch_limit {P : (Finset (ℤ × ℤ))} {allow : (Finset (ℤ × ℤ)) → Prop} {v : (ℤ × ℤ)}
    (valid : ∀ A, allow A → IsCopy P A)
    (loc : ∀ W : (Finset (ℤ × ℤ)), ∃ T : Finset (Finset (ℤ × ℤ)), (∀ A ∈ T, allow A) ∧
      (∀ x ∈ W, ∃! A, A ∈ T ∧ x ∈ A) ∧
      (∀ x ∈ W, x + v ∈ W → ∀ A ∈ T, x ∈ A → A.image (· + v) ∈ T)) :
    ∃ T : Set (Finset (ℤ × ℤ)), (∀ A ∈ T, allow A) ∧ (∀ x, ∃! A, A ∈ T ∧ x ∈ A) ∧
      (∀ A ∈ T, A.image (· + v) ∈ T) := by
  classical
  obtain ⟨D, hD⟩ := small_options P
  choose t good exactW shift using loc
  have pick (W : (Finset (ℤ × ℤ))) (x : ↥W) : ∃ A : ↥(D x.val), A.val ∈ t W ∧ x.val ∈ A.val := by
    obtain ⟨A, ⟨ha, hx⟩, _⟩ := exactW W _ x.property
    exact ⟨⟨A, hD _ _ hx (valid _ (good W A ha))⟩, ha, hx⟩
  choose g hg using pick
  obtain ⟨f, hf⟩ := rado_selection_subtype (β := fun x => ↥(D x)) g
  let A := fun x => (f x).val
  have pair (x y : (ℤ × ℤ)) :
      ∃ W : (Finset (ℤ × ℤ)), x ∈ W ∧ y ∈ W ∧ A x ∈ t W ∧ x ∈ A x ∧ A y ∈ t W ∧ y ∈ A y := by
    let S : (Finset (ℤ × ℤ)) := {x, y}
    have hx : x ∈ S := by simp [S]
    have hy : y ∈ S := by simp [S]
    obtain ⟨W, hw, eq⟩ := hf S
    have eqx : A x = (g W ⟨x, hw hx⟩).val := congrArg Subtype.val (eq ⟨x, hx⟩)
    have eqy : A y = (g W ⟨y, hw hy⟩).val := congrArg Subtype.val (eq ⟨y, hy⟩)
    have ax : A x ∈ t W ∧ x ∈ A x := by rw [eqx]; exact hg W _
    have ay : A y ∈ t W ∧ y ∈ A y := by rw [eqy]; exact hg W _
    exact ⟨W, hw hx, hw hy, ax.1, ax.2, ay⟩
  refine ⟨Set.range A, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨W, _, _, h, _⟩ := pair x x
    exact good W _ h
  · intro x
    obtain ⟨_, _, _, _, hx, _⟩ := pair x x
    refine ⟨A x, ⟨⟨x, rfl⟩, hx⟩, ?_⟩
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨W, hw, _, ax, _, ay, _⟩ := pair x y
    exact (exactW W _ hw).unique ⟨ay, hy⟩ ⟨ax, hx⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨W, hx, hy, ax, xx, ay, yy⟩ := pair x (x + v)
    exact ⟨x + v, (exactW W _ hy).unique ⟨ay, yy⟩
      ⟨shift W _ hx hy _ ax xx, mem_image_of_mem _ xx⟩⟩

lemma to_windows {P : (Finset (ℤ × ℤ))} (h : TilesBy P Set.univ) (W : (Finset (ℤ × ℤ))) :
    ∃ T : Finset (Finset (ℤ × ℤ)), (∀ A ∈ T, IsCopy P A) ∧ ∀ x ∈ W, ∃! A, A ∈ T ∧ x ∈ A := by
  classical
  obtain ⟨S, cp, uniq⟩ := h
  choose t ht using fun x => (uniq x (Set.mem_univ _)).exists
  refine ⟨W.image t, ?_, ?_⟩
  · intro A ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact (cp _ (ht x).1).1
  · intro x hx
    refine ⟨t x, ⟨mem_image_of_mem t hx, (ht x).2⟩, ?_⟩
    rintro A ⟨ha, hxa⟩
    obtain ⟨y, _, rfl⟩ := mem_image.mp ha
    exact (uniq x trivial).unique ⟨(ht y).1, hxa⟩ (ht x)

lemma from_windows {P : (Finset (ℤ × ℤ))} {allow : (Finset (ℤ × ℤ)) → Prop} (valid : ∀ A, allow A → IsCopy P A)
    (loc : ∀ W : (Finset (ℤ × ℤ)), ∃ T : Finset (Finset (ℤ × ℤ)), (∀ A ∈ T, allow A) ∧
      ∀ x ∈ W, ∃! A, A ∈ T ∧ x ∈ A) :
    ∃ T : Set (Finset (ℤ × ℤ)), (∀ A ∈ T, allow A) ∧ ∀ x, ∃! A, A ∈ T ∧ x ∈ A := by
  have h := patch_limit (v := 0) valid
  suffices step : ∀ W : (Finset (ℤ × ℤ)), ∃ T : Finset (Finset (ℤ × ℤ)), (∀ A ∈ T, allow A) ∧
      (∀ x ∈ W, ∃! A, A ∈ T ∧ x ∈ A) ∧
      (∀ x ∈ W, x + 0 ∈ W → ∀ A ∈ T, x ∈ A → A.image (· + 0) ∈ T) by
    obtain ⟨T, ct, ex, _⟩ := h step
    exact ⟨T, ct, ex⟩
  intro W
  obtain ⟨T, ht, ex⟩ := loc W
  exact ⟨T, ht, ex, fun _ _ _ _ ha _ => by simpa using ha⟩

/-- The supertile itself may depend on the test window, as long as it comes from
one finite menu. A single member of that menu then works on the whole plane. -/
theorem finite_menu {K : Finset (Finset (ℤ × ℤ))} {good : (Finset (ℤ × ℤ)) → Prop}
    (loc : ∀ W : (Finset (ℤ × ℤ)), ∃ Q ∈ K, good Q ∧ ∃ T : Finset (Finset (ℤ × ℤ)),
      (∀ A ∈ T, IsCopy Q A) ∧ ∀ x ∈ W, ∃! A, A ∈ T ∧ x ∈ A) :
    ∃ Q ∈ K, good Q ∧ TilesBy Q Set.univ := by
  classical
  choose q hq g t ct uniq using loc
  let f := fun W : (Finset (ℤ × ℤ)) => fun _ : (ℤ × ℤ) => (⟨q W, hq W⟩ : ↥K)
  obtain ⟨a, ha⟩ := rado_selection (β := fun _ : (ℤ × ℤ) => ↥K) f
  let Q := (a 0).val
  have pick (W : (Finset (ℤ × ℤ))) : ∃ V, W ⊆ V ∧ Q = q V := by
    obtain ⟨V, hv, eq⟩ := ha (insert 0 W)
    exact ⟨V, (subset_insert _ _).trans hv, congrArg Subtype.val (eq 0 (mem_insert_self _ _))⟩
  have cover (W : (Finset (ℤ × ℤ))) : ∃ T : Finset (Finset (ℤ × ℤ)), (∀ A ∈ T, IsCopy Q A) ∧
      ∀ x ∈ W, ∃! A, A ∈ T ∧ x ∈ A := by
    obtain ⟨V, hv, eq⟩ := pick W
    rw [eq]
    exact ⟨t V, ct V, fun x hx => uniq V x (hv hx)⟩
  obtain ⟨S, cs, ex⟩ := from_windows (P := Q) (allow := IsCopy Q) (fun _ h => h) cover
  obtain ⟨V, _, eq⟩ := pick ∅
  exact ⟨Q, (a 0).property, eq.symm ▸ g V,
    S, fun A hA => ⟨cs A hA, Set.subset_univ _⟩, fun x _ => ex x⟩

end PolyPatch
-- END REUSED LEMMAS.

/-! ### Consecutive pairing on chains, rays and even cycles -/

lemma equal_parity {α : Type} {g : α → α} (inj : Injective g)
    (cycles : ∀ x n, g^[n] x = x → n % 2 = 0)
    {x : α} {i j : ℕ} (e : g^[i] x = g^[j] x) : i % 2 = j % 2 := by
  have one (a b : ℕ) (h : a ≤ b) (eq : g^[a] x = g^[b] x) : a % 2 = b % 2 := by
    have t : g^[b - a] x = x := by
      apply inj.iterate a
      rwa [← iterate_add_apply, Nat.add_sub_of_le h, eq_comm]
    have := cycles x _ t
    omega
  rcases le_total i j with h | h
  · exact one i j h e
  · exact (one j i h e.symm).symm

lemma adjacent_pairs {α : Type} (g : α → α) (inj : Injective g)
    (cycles : ∀ x n, g^[n] x = x → n % 2 = 0) :
    ∃ S : Set α, ∀ x, ∃! y, y ∈ S ∧ (x = y ∨ x = g y) := by
  classical
  let C := fun x => {y : α | ∃ i j : ℕ, g^[i] x = g^[j] y}
  have same (x) : C (g x) = C x := by
    ext y
    constructor
    · rintro ⟨i,j,e⟩
      exact ⟨i+1,j,by rwa [iterate_succ_apply]⟩
    · rintro ⟨i,j,e⟩
      exact ⟨i,j+1,by rw [← iterate_succ_apply, iterate_succ_apply', iterate_succ_apply', e]⟩
  have root : ∀ U : Set α, U.Nonempty → ∃ r ∈ U,
      (∃ y ∈ U, y ∉ Set.range g) → r ∉ Set.range g := by
    intro U hU
    by_cases h : ∃ y ∈ U, y ∉ Set.range g
    · obtain ⟨y,hy,ny⟩ := h
      exact ⟨y,hy,fun _ => ny⟩
    obtain ⟨y,hy⟩ := hU
    exact ⟨y,hy,fun e => (h e).elim⟩
  choose rep mem_rep rep_first using root
  have self (x) : x ∈ C x := ⟨0,0,rfl⟩
  let r := fun x => rep (C x) ⟨x,self x⟩
  have r_step (x) : r (g x) = r x := by
    unfold r
    exact congrArg (fun U : {s : Set α // s.Nonempty} => rep U.val U.property)
      (show (⟨C (g x), g x, self (g x)⟩ : {s : Set α // s.Nonempty}) =
        ⟨C x,x,self x⟩ from Subtype.ext (same x))
  let S := {x | ∃ i j : ℕ, g^[i] x = g^[j] (r x) ∧ i % 2 = j % 2}
  have parity (x) {i j : ℕ} (e : g^[i] x = g^[j] (r x)) :
      x ∈ S ↔ i % 2 = j % 2 := by
    refine ⟨?_, fun h => ⟨i,j,e,h⟩⟩
    rintro ⟨a,b,h,hp⟩
    have he : g^[b+i] x = g^[j+a] x := by
      rw [iterate_add_apply, e, ← iterate_add_apply, Nat.add_comm b j,
        iterate_add_apply g j a, h, ← iterate_add_apply]
    have := equal_parity inj cycles he
    omega
  have toggle (x) : g x ∈ S ↔ x ∉ S := by
    obtain ⟨i,j,e⟩ := (show r x ∈ C x from mem_rep _ _)
    have he : g^[i] (g x) = g^[j+1] (r (g x)) := by
      rw [r_step, ← iterate_succ_apply, iterate_succ_apply', iterate_succ_apply', e]
    rw [parity _ he, parity _ e]
    omega
  have source (x) (h : x ∉ Set.range g) : x ∈ S := by
    have hr : r x ∉ Set.range g := rep_first _ _ ⟨x,self x,h⟩
    obtain ⟨i,j,e⟩ := (show r x ∈ C x from mem_rep _ _)
    apply (parity x e).mpr
    rcases le_total i j with hij | hij
    · have t : x = g^[j-i] (r x) := by
        apply inj.iterate i
        rwa [← iterate_add_apply, Nat.add_sub_of_le hij]
      cases hv : j-i with
      | zero => omega
      | succ n =>
        rw [hv, iterate_succ_apply'] at t
        exact (h ⟨_,t.symm⟩).elim
    · have t : g^[i-j] x = r x := by
        apply inj.iterate j
        rwa [← iterate_add_apply, Nat.add_sub_of_le hij]
      cases hv : i-j with
      | zero => omega
      | succ n =>
        rw [hv, iterate_succ_apply'] at t
        exact (hr ⟨_,t⟩).elim
  refine ⟨S, ?_⟩
  intro x
  by_cases hx : x ∈ S
  · refine ⟨x, ⟨hx, Or.inl rfl⟩, ?_⟩
    rintro y ⟨hy,h|h⟩
    · exact h.symm
    · exact ((toggle y).mp (h ▸ hx) hy).elim
  have h : x ∈ Set.range g := by by_contra h; exact hx (source _ h)
  obtain ⟨y,rfl⟩ := h
  refine ⟨y, ⟨by by_contra hn; exact hx ((toggle y).mpr hn), Or.inr rfl⟩, ?_⟩
  rintro z ⟨hz,he|he⟩
  · exact (hx (he.symm ▸ hz)).elim
  · exact inj he.symm

/-! ### Relative motions of marked copies -/

lemma turn_add (k : ℕ) (x y : ℤ × ℤ) :
    rot90^[k] (x + y) = rot90^[k] x + rot90^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', ih]
    ext <;> simp [rot90, add_comm]

lemma turn_zero (k : ℕ) : rot90^[k] (0 : ℤ × ℤ) = 0 := by
  simpa using turn_add k 0 0

lemma turn_sub (k : ℕ) (x y : ℤ × ℤ) :
    rot90^[k] (x - y) = rot90^[k] x - rot90^[k] y := by
  apply eq_sub_of_add_eq
  rw [← turn_add, sub_add_cancel]

lemma turn_inj (k : ℕ) : Injective (rot90^[k]) := by
  apply Injective.iterate
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [rot90, and_comm] using h

lemma turn_mod (k : ℕ) (x : ℤ × ℤ) : rot90^[k % 4] x = rot90^[k] x := by
  have four : rot90^[4] = id := by
    funext z
    simp [iterate_succ_apply', rot90]
  calc
    _ = rot90^[k % 4 + 4 * (k / 4)] x := by
      rw [iterate_add_apply, iterate_mul, four, iterate_id, id_eq]
    _ = _ := by rw [Nat.mod_add_div]

lemma copy_size {P A : Finset (ℤ × ℤ)} (h : IsCopy P A) : A.card = P.card := by
  obtain ⟨k,v,rfl⟩ := h
  exact card_image_of_injective _ (fun _ _ he => turn_inj k (add_right_cancel he))

lemma motion_pairs {α : Type} (g : α → α) (u : α → ℤ × ℤ) (k : α → ℕ)
    (r : ℕ) (d : ℤ × ℤ) (hu : Injective u) (kk : ∀ x, k x < 4) (hr : r < 4)
    (hd : d ≠ 0) (step : ∀ x, u (g x) = u x + rot90^[k x] d)
    (angle : ∀ x, k (g x) = (k x + r) % 4) :
    ∃ S : Set α, ∀ x, ∃! y, y ∈ S ∧ (x = y ∨ x = g y) := by
  have inj : Injective g := by
    intro x y e
    have a : k x = k y := by
      have h := congrArg k e
      rw [angle, angle] at h
      have := kk x
      have := kk y
      omega
    have h := congrArg u e
    rw [step, step, a] at h
    exact hu (add_right_cancel h)
  apply adjacent_pairs g inj
  intro x n e
  have ka (m : ℕ) : k (g^[m] x) = (k x + m * r) % 4 := by
    induction m with
    | zero => simpa using (Nat.mod_eq_of_lt (kk x)).symm
    | succ m ih =>
      rw [iterate_succ_apply', angle, ih, Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]
  by_cases hr0 : r = 0
  · have path (m : ℕ) : u (g^[m] x) = u x + m • rot90^[k x] d := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [iterate_succ_apply', step, ih, ka, hr0, mul_zero, add_zero,
          Nat.mod_eq_of_lt (kk x), succ_nsmul, add_assoc]
    have h := path n
    rw [e, eq_comm, add_eq_left] at h
    have nz : rot90^[k x] d ≠ 0 := fun hz =>
      hd (turn_inj (k x) (hz.trans (turn_zero _).symm))
    by_contra hh
    have hn : n ≠ 0 := by omega
    apply nz
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simpa [Int.nsmul_eq_mul, hn, Prod.ext_iff] using And.intro hx hy
  have h := ka n
  rw [e] at h
  have := kk x
  have he : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases he with rfl|rfl|rfl <;> omega

lemma paired_tiles {α : Type} (tile : α → Finset (ℤ × ℤ)) (g : α → α)
    (Q : Finset (ℤ × ℤ)) (cover : ∀ z, ∃! x, z ∈ tile x)
    (pairs : ∃ S : Set α, ∀ x, ∃! y, y ∈ S ∧ (x = y ∨ x = g y))
    (copy : ∀ x, IsCopy Q (tile x ∪ tile (g x))) : TilesBy Q Set.univ := by
  obtain ⟨S,pair⟩ := pairs
  let F := fun x => tile x ∪ tile (g x)
  refine ⟨F '' S, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨copy x, Set.subset_univ _⟩
  intro z _
  obtain ⟨i,hi,ui⟩ := cover z
  have iff_mem (x) : z ∈ F x ↔ i = x ∨ i = g x := by
    rw [show F x = tile x ∪ tile (g x) from rfl, mem_union]
    constructor
    · exact Or.imp (fun h => (ui _ h).symm) (fun h => (ui _ h).symm)
    · rintro (rfl | h)
      · exact .inl hi
      · exact .inr (h ▸ hi)
  obtain ⟨x,⟨hx,hix⟩,ux⟩ := pair i
  refine ⟨F x, ⟨⟨x,hx,rfl⟩,(iff_mem x).mpr hix⟩, ?_⟩
  rintro _ ⟨⟨y,hy,rfl⟩,hz⟩
  exact congrArg F (ux _ ⟨hy,(iff_mem y).mp hz⟩)

lemma dimer_grows {P : Finset (ℤ × ℤ)} (poly : IsPolyomino P)
    (h : ∃ A B : Finset (ℤ × ℤ), IsCopy P A ∧ IsCopy P B ∧ Disjoint A B ∧
      (∃ x ∈ A, ∃ y ∈ B, Adj x y) ∧ TilesBy (A ∪ B) Set.univ) :
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ := by
  obtain ⟨A,B,hA,hB,dis,⟨x,hx,y,hy,hxy⟩,plane⟩ := h
  refine ⟨A ∪ B, PolyPatch.join (PolyPatch.copy_poly poly hA) (PolyPatch.copy_poly poly hB)
    hx hy hxy, ?_, ?_, plane⟩
  · rw [card_union_of_disjoint dis, copy_size hA, copy_size hB]
    exact Nat.lt_add_of_pos_right (card_pos.mpr poly.1)
  refine ⟨{A,B}, ?_, ?_⟩
  · intro C hC
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hC
    rcases hC with rfl | rfl
    · exact ⟨hA, fun _ h => mem_union.mpr (.inl h)⟩
    · exact ⟨hB, fun _ h => mem_union.mpr (.inr h)⟩
  intro c hc
  have e : ¬ (c ∈ A ∧ c ∈ B) := fun h => disjoint_left.mp dis h.1 h.2
  simp only [mem_coe, mem_union] at hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hc with ha | hb
  · refine ⟨A,⟨.inl rfl,ha⟩,?_⟩
    rintro C ⟨h|rfl,hc⟩
    · exact h
    · exact (e ⟨ha,hc⟩).elim
  · refine ⟨B,⟨.inr rfl,hb⟩,?_⟩
    rintro C ⟨rfl|h,hc⟩
    · exact (e ⟨hc,hb⟩).elim
    · exact h

/-- A single relative motion across a side gives a congruent connected
pair on each arrow. Only the starting points of alternate arrows are used. -/
lemma fixed_motion {P : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (ha : a ∈ P) (hb : b ∉ P) (ab : Adj a b)
    {α : Type} (g : α → α) (u : α → ℤ × ℤ) (k : α → ℕ)
    (r : ℕ) (d : ℤ × ℤ) (hu : Injective u) (kk : ∀ x, k x < 4) (hr : r < 4)
    (cover : ∀ z, ∃! x, z ∈ P.image (fun c => u x + rot90^[k x] (c - a)))
    (step : ∀ x, u (g x) = u x + rot90^[k x] d)
    (angle : ∀ x, k (g x) = (k x + r) % 4)
    (hit : ∃ p ∈ P, d + rot90^[r] (p - a) = b - a) :
    ∃ A B : Finset (ℤ × ℤ), IsCopy P A ∧ IsCopy P B ∧ Disjoint A B ∧
      (∃ x ∈ A, ∃ y ∈ B, Adj x y) ∧ TilesBy (A ∪ B) Set.univ := by
  obtain ⟨p,hp,hit⟩ := hit
  obtain ⟨o,_⟩ := (cover 0).exists
  have hd : d ≠ 0 := by
    intro eq
    have ho : g o = o := hu (by rw [step, eq, turn_zero, add_zero])
    have hk := angle o
    rw [ho] at hk
    have := kk o
    have hr0 : r = 0 := by omega
    rw [hr0, eq, zero_add, iterate_zero_apply] at hit
    have he : p = b := by simpa using hit
    exact hb (he ▸ hp)
  let A := P.image (fun c => c - a)
  let B := P.image (fun c => d + rot90^[r] (c - a))
  let tile := fun x => P.image (fun c => u x + rot90^[k x] (c - a))
  let t := fun x c => rot90^[k x] c + u x
  have first (x) : A.image (t x) = tile x := by
    unfold A tile t
    rw [image_image]
    exact image_congr (fun z _ => add_comm _ _)
  have second (x) : B.image (t x) = tile (g x) := by
    unfold B tile t
    rw [image_image]
    apply image_congr
    intro z _
    simp only [comp_apply, turn_add, ← iterate_add_apply, step, angle, turn_mod]
    abel
  refine ⟨A,B,⟨0,-a,?_⟩,⟨r,d - rot90^[r] a,?_⟩,?_,?_,?_⟩
  · simp [A, sub_eq_add_neg]
  · unfold B
    apply image_congr
    intro z _
    simp only [turn_sub]
    abel
  · apply disjoint_left.mpr
    intro z hzA hzB
    have z1 : t o z ∈ tile o := first o ▸ mem_image_of_mem (t o) hzA
    have z2 : t o z ∈ tile (g o) := second o ▸ mem_image_of_mem (t o) hzB
    have ho : g o = o := (cover _).unique z2 z1
    have e := step o
    rw [ho,eq_comm,add_eq_left] at e
    exact hd (turn_inj _ (e.trans (turn_zero _).symm))
  · refine ⟨a - a,mem_image_of_mem (fun c => c - a) ha,b - a,
      mem_image.mpr ⟨p,hp,hit⟩,?_⟩
    simpa only [sub_eq_add_neg] using PolyPatch.adj_shift ab (-a)
  exact paired_tiles tile g (A ∪ B) cover (motion_pairs g u k r d hu kk hr hd step angle)
    (fun x => ⟨k x,u x,by change tile x ∪ tile (g x) = (A ∪ B).image (t x)
                          rw [image_union,first,second]⟩)

lemma marked_cover {P : Finset (ℤ × ℤ)} {a : ℤ × ℤ} (ha : a ∈ P)
    (f : (ℤ × ℤ) → Fin 4 × ↥P)
    (coherent : ∀ x, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) :
    ∀ z, ∃! x : {u : ℤ × ℤ // (f u).2.val = a},
      z ∈ P.image (fun c => x.val + rot90^[(f x.val).1.val] (c - a)) := by
  intro z
  let u := z + rot90^[(f z).1.val] (a - (f z).2.val)
  have e : f u = ((f z).1,⟨a,ha⟩) := coherent z ⟨a,ha⟩
  refine ⟨⟨u,by rw [e]⟩,?_,?_⟩
  · refine mem_image.mpr ⟨(f z).2.val, (f z).2.property, ?_⟩
    change u + rot90^[(f u).1.val] ((f z).2.val - a) = z
    rw [e]
    unfold u
    simp only [turn_sub]
    abel
  intro x hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
  have ex := coherent x.val ⟨c,hc⟩
  rw [x.property] at ex
  apply Subtype.ext
  change x.val = u
  unfold u
  rw [ex]
  simp only [turn_sub]
  abel

lemma fixed_contact {P : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (ha : a ∈ P) (hb : b ∉ P) (ab : Adj a b)
    (f : (ℤ × ℤ) → Fin 4 × ↥P)
    (coherent : ∀ x, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p))
    (single : ¬ ∃ S : Finset (ℤ × ℤ), ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card = 2) :
    ∃ A B : Finset (ℤ × ℤ), IsCopy P A ∧ IsCopy P B ∧ Disjoint A B ∧
      (∃ x ∈ A, ∃ y ∈ B, Adj x y) ∧ TilesBy (A ∪ B) Set.univ := by
  let M := {u : ℤ × ℤ // (f u).2.val = a}
  let k := fun x : M => (f x.val).1.val
  let y := fun x : M => x.val + rot90^[k x] (b - a)
  have cv := marked_cover ha f coherent
  obtain ⟨o,_⟩ := (cv 0).exists
  let r := ((f (y o)).1.val + 4 - k o) % 4
  let p := (f (y o)).2.val
  have same (x : M) :
      (((f (y x)).1.val + 4 - k x) % 4, (f (y x)).2.val) = (r,p) := by
    by_contra h
    apply single
    refine ⟨{x.val,o.val},?_⟩
    simp only [filter_insert, x.property, o.property, if_true, filter_singleton, image_insert,
      image_singleton]
    exact card_pair h
  have turn (x : M) : (f (y x)).1.val = (k x + r) % 4 := by
    have he := (Prod.mk.inj (same x)).1
    have h0 : k x < 4 := (f x.val).1.isLt
    have h1 := (f (y x)).1.isLt
    omega
  have cell (x : M) : (f (y x)).2.val = p := (Prod.mk.inj (same x)).2
  let z := fun x : M => y x + rot90^[(f (y x)).1.val] (a - p)
  have mark (x : M) : f (z x) = ((f (y x)).1,⟨a,ha⟩) := by
    have h := coherent (y x) ⟨a,ha⟩
    rw [cell] at h
    exact h
  let g := fun x : M => (⟨z x, by rw [mark]⟩ : M)
  let d := (b - a) + rot90^[r] (a - p)
  refine fixed_motion ha hb ab g Subtype.val k r d Subtype.val_injective
    (fun x => (f x.val).1.isLt) (Nat.mod_lt _ (by decide)) cv ?_ ?_ ?_
  · intro x
    change z x = x.val + rot90^[k x] d
    unfold z d
    rw [turn,turn_mod,iterate_add_apply,turn_add,← add_assoc]
  · intro x
    change (f (z x)).1.val = _
    rw [mark]
    exact turn x
  · refine ⟨p,(f (y o)).2.property,?_⟩
    unfold d
    rw [turn_sub,turn_sub r p]
    abel

/-! ### Passing from finite tests to the low-ambiguity case -/

lemma mark_limit {P : Finset (ℤ × ℤ)} (tests : ∀ W : Finset (ℤ × ℤ), ∃ f : (ℤ × ℤ) → Fin 4 × ↥P,
      (∀ x ∈ W, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) ∧
      ∀ a ∈ P, ∀ b ∉ P, Adj a b → ∀ S : Finset (ℤ × ℤ), S ⊆ W →
        ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card ≤ 2) :
    (∃ f : (ℤ × ℤ) → Fin 4 × ↥P,
      (∀ x, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) ∧
      ∀ a ∈ P, ∀ b ∉ P, Adj a b → ∀ S : Finset (ℤ × ℤ),
        ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card ≤ 2) := by
  classical
  choose f coh low using tests
  obtain ⟨g,agree⟩ := rado_selection (β := fun _ : ℤ × ℤ => Fin 4 × ↥P) f
  refine ⟨g,?_,?_⟩
  · intro x p
    let z := x + rot90^[(g x).1.val] (p.val - (g x).2.val)
    obtain ⟨W,sub,e⟩ := agree {x,z}
    have hx : x ∈ ({x,z} : Finset (ℤ × ℤ)) := by simp
    have hz : z ∈ ({x,z} : Finset (ℤ × ℤ)) := by simp
    exact (e z hz).trans (by unfold z; rw [e x hx]; exact coh W x (sub hx) p)
  intro a ha b hb ab S
  let y := fun x => x + rot90^[(g x).1.val] (b - a)
  obtain ⟨W,sub,e⟩ := agree (S ∪ S.image y)
  have e1 (x) (hx : x ∈ S) := e x (mem_union_left _ hx)
  have e2 (x) (hx : x ∈ S) := e (y x) (mem_union_right _ (mem_image_of_mem y hx))
  have eq : S.filter (fun x => (g x).2.val = a) =
      S.filter (fun x => (f W x).2.val = a) :=
    filter_congr (fun x hx => by rw [e1 x hx])
  rw [eq]
  refine le_trans (le_of_eq (congrArg card (image_congr ?_)))
    (low W a ha b hb ab S (subset_union_left.trans sub))
  intro x hx
  have hs := (mem_filter.mp hx).1
  have ey := e2 x hs
  unfold y at ey
  rw [e1 x hs] at ey
  simp only [ey, e1 x hs]

lemma low_choices (task : H1) {P : Finset (ℤ × ℤ)}
    (poly : IsPolyomino P) (plane : TilesBy P Set.univ)
    (free : ¬ ∃ (T : Set (Finset (ℤ × ℤ))) (v : ℤ × ℤ), v ≠ 0 ∧ (∀ A ∈ T, IsCopy P A) ∧
      (∀ x, ∃! A, A ∈ T ∧ x ∈ A) ∧ (∀ A ∈ T, A.image (· + v) ∈ T))
    (marked : (∃ f : (ℤ × ℤ) → Fin 4 × ↥P,
      (∀ x, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) ∧
      ∀ a ∈ P, ∀ b ∉ P, Adj a b → ∀ S : Finset (ℤ × ℤ),
        ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card ≤ 2)) :
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ := by
  obtain ⟨f,coh,low⟩ := marked
  apply dimer_grows poly
  by_cases twice : ∀ a ∈ P, ∀ b ∉ P, Adj a b →
      ∃ S : Finset (ℤ × ℤ), ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card = 2
  · exact task P poly plane free ⟨f,coh,fun a ha b hb ab =>
      ⟨low a ha b hb ab, twice a ha b hb ab⟩⟩
  simp only [not_forall] at twice
  obtain ⟨a,ha,b,hb,ab,missing⟩ := twice
  exact fixed_contact ha hb ab f coh missing

/-! ### Normalizing a patch of bounded area -/

lemma span_bound {Q : Finset (ℤ × ℤ)} (poly : IsPolyomino Q)
    (h : (ℤ × ℤ) → ℤ) (step : ∀ x y, Adj x y → h y ≤ h x + 1)
    (x : ℤ × ℤ) (hx : x ∈ Q) (y : ℤ × ℤ) (hy : y ∈ Q) :
    h y - h x ≤ (Q.card : ℤ) := by
  have sub : Icc (h x) (h y) ⊆ Q.image h := by
    intro c hc
    obtain ⟨left,right⟩ := mem_Icc.mp hc
    have walk (z : ℤ × ℤ)
        (path : ReflTransGen (fun a b => a ∈ Q ∧ b ∈ Q ∧ Adj a b) x z)
        (hz : c ≤ h z) : c ∈ Q.image h := by
      induction path with
      | refl => exact mem_image.mpr ⟨x,hx,le_antisymm left hz⟩
      | @tail a b _ e ih =>
        by_cases ha : c ≤ h a
        · exact ih ha
        have := step a b e.2.2
        exact mem_image.mpr ⟨b,e.2.1,by omega⟩
    exact walk y (poly.2 x hx y hy) right
  have hcard := (card_le_card sub).trans card_image_le
  rw [Int.card_Icc] at hcard
  omega

lemma finite_box {Q : Finset (ℤ × ℤ)} {B : ℕ} (poly : IsPolyomino Q) (size : Q.card ≤ B)
    {x : ℤ × ℤ} (hx : x ∈ Q) :
    Q.image (· + -x) ∈ (Icc (-(B : ℤ), -(B : ℤ)) ((B : ℤ), (B : ℤ))).powerset := by
  have one : ∀ a b, Adj a b → b.1 ≤ a.1 + 1 := by
    intro a b e
    unfold Adj at e
    have := abs_nonneg (a.2 - b.2)
    have := (abs_sub_le_iff.mp (show |a.1 - b.1| ≤ 1 by omega)).2
    omega
  have two : ∀ a b, Adj a b → b.2 ≤ a.2 + 1 := by
    intro a b e
    unfold Adj at e
    have := abs_nonneg (a.1 - b.1)
    have := (abs_sub_le_iff.mp (show |a.2 - b.2| ≤ 1 by omega)).2
    omega
  apply mem_powerset.mpr
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  have := span_bound poly Prod.fst one x hx y hy
  have := span_bound poly Prod.fst one y hy x hx
  have := span_bound poly Prod.snd two x hx y hy
  have := span_bound poly Prod.snd two y hy x hx
  simp only [mem_Icc, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  omega

lemma moved_uniquely {T : Set (Finset (ℤ × ℤ))} {y : ℤ × ℤ}
    (uniq : ∃! A, A ∈ T ∧ y ∈ A) (v : ℤ × ℤ) :
    ∃! B, B ∈ (fun A : Finset (ℤ × ℤ) => A.image (· + v)) '' T ∧ y + v ∈ B := by
  obtain ⟨A,⟨ha,hy⟩,u⟩ := uniq
  refine ⟨A.image (· + v), ⟨⟨A,ha,rfl⟩,mem_image_of_mem _ hy⟩,?_⟩
  rintro B ⟨⟨C,hc,rfl⟩,h⟩
  obtain ⟨z,hz,e⟩ := mem_image.mp h
  have he : z = y := add_right_cancel e
  rw [u C ⟨hc,he ▸ hz⟩]

lemma shift_tiling {P Q : Finset (ℤ × ℤ)} (covered : TilesBy P ↑Q) (v : ℤ × ℤ) :
    TilesBy P ↑(Q.image (· + v)) := by
  obtain ⟨T,valid,ex⟩ := covered
  refine ⟨(fun A : Finset (ℤ × ℤ) => A.image (· + v)) '' T,?_,?_⟩
  · rintro B ⟨A,ha,rfl⟩
    refine ⟨PolyPatch.copy_shift (valid _ ha).1 v,?_⟩
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ ((valid _ ha).2 hc)
  intro z hz
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  exact moved_uniquely (ex c hc) v

lemma same_copies {Q A : Finset (ℤ × ℤ)} (copy : IsCopy Q A) (v : ℤ × ℤ) :
    IsCopy (Q.image (· + v)) A := by
  obtain ⟨k,d,rfl⟩ := copy
  refine ⟨k,d - rot90^[k] v,?_⟩
  rw [image_image]
  apply image_congr
  intro z _
  simp only [comp_apply,turn_add]
  abel

/-! ### Removing sparse defects on any prescribed finite window -/

lemma clear_translate (W bad : Finset (ℤ × ℤ)) (R : ℤ) (n : ℕ)
    (bounds : ∀ x ∈ W, max |x.1| |x.2| ≤ R) (large : 2 * R ≤ (n : ℤ))
    (few : W.card * bad.card < n * n) :
    ∃ v : ℤ × ℤ, ∀ x ∈ W, x + v ∈ Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ), (n : ℤ)) ∧
      x + v ∉ bad := by
  let I := Ico (-R) ((n : ℤ) - R)
  let D := (W ×ˢ bad).image (fun p => p.2 - p.1)
  have hi : I.card = n := by
    unfold I
    rw [Int.card_Ico]
    omega
  have less : D.card < (I ×ˢ I).card := by
    unfold D
    refine lt_of_le_of_lt card_image_le ?_
    rwa [card_product, card_product, hi]
  have out : ¬ (I ×ˢ I) ⊆ D := fun h => (not_le.mpr less) (card_le_card h)
  obtain ⟨v,hv,hv'⟩ := not_subset.mp out
  obtain ⟨v1,v2⟩ := mem_product.mp hv
  have := mem_Ico.mp v1
  have := mem_Ico.mp v2
  refine ⟨v,?_⟩
  intro x hx
  obtain ⟨h1,h2⟩ := max_le_iff.mp (bounds x hx)
  have := abs_le.mp h1
  have := abs_le.mp h2
  constructor
  · simp only [mem_Icc, Prod.le_def, Prod.fst_add, Prod.snd_add]
    omega
  intro e
  apply hv'
  exact mem_image.mpr ⟨(x,x + v),mem_product.mpr ⟨hx,e⟩,add_sub_cancel_left _ _⟩

lemma exactly_one (T : Finset (Finset (ℤ × ℤ))) (z : ℤ × ℤ)
    (one : (T.filter (fun A => z ∈ A)).card = 1) :
    ∃! A, A ∈ (↑T : Set (Finset (ℤ × ℤ))) ∧ z ∈ A := by
  obtain ⟨A,h⟩ := card_eq_one.mp one
  refine ⟨A,mem_filter.mp (show A ∈ T.filter (fun B => z ∈ B) by rw [h]; exact mem_singleton_self _),?_⟩
  intro B hB
  have hb : B ∈ T.filter (fun B => z ∈ B) := mem_filter.mpr hB
  rwa [h,mem_singleton] at hb

lemma window_cover {Q : Finset (ℤ × ℤ)} (W : Finset (ℤ × ℤ))
    (T : Finset (Finset (ℤ × ℤ))) (copies : ∀ A ∈ T, IsCopy Q A)
    (R : ℤ) (n : ℕ) (bounds : ∀ x ∈ W, max |x.1| |x.2| ≤ R) (large : 2 * R ≤ (n : ℤ))
    (few : W.card * ((Finset.Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ), (n : ℤ))).filter
      (fun x => (T.filter (fun A => x ∈ A)).card ≠ 1)).card < n * n) :
    ∃ U : Finset (Finset (ℤ × ℤ)), (∀ A ∈ U, IsCopy Q A) ∧
      ∀ x ∈ W, ∃! A, A ∈ U ∧ x ∈ A := by
  obtain ⟨v,hv⟩ := clear_translate W _ R n bounds large few
  refine ⟨T.image (fun A => A.image (· + -v)),?_,?_⟩
  · intro B hB
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hB
    exact PolyPatch.copy_shift (copies _ ha) _
  intro x hx
  have he : (T.filter (fun A => x + v ∈ A)).card = 1 := by
    by_contra bad
    exact (hv x hx).2 (mem_filter.mpr ⟨(hv x hx).1,bad⟩)
  have uniq := moved_uniquely (exactly_one T (x+v) he) (-v)
  simpa [← Finset.coe_image, add_assoc] using uniq

lemma sparse_limit {P : Finset (ℤ × ℤ)} (scale : ∃ B : ℕ, ∀ r : ℕ, 0 < r → ∃ n : ℕ, r ≤ n ∧
      ∃ (Q : Finset (ℤ × ℤ)) (T : Finset (Finset (ℤ × ℤ))), IsPolyomino Q ∧
        P.card < Q.card ∧ Q.card ≤ B ∧ TilesBy P ↑Q ∧ (∀ A ∈ T, IsCopy Q A) ∧
        r * ((Finset.Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ), (n : ℤ))).filter
          (fun x => (T.filter (fun A => x ∈ A)).card ≠ 1)).card < n * n) :
    ∃ Q : Finset (ℤ × ℤ), IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q ∧
      TilesBy Q Set.univ := by
  obtain ⟨B,approx⟩ := scale
  let K := (Icc (-(B : ℤ), -(B : ℤ)) ((B : ℤ), (B : ℤ))).powerset
  let good := fun Q : Finset (ℤ × ℤ) => IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q
  have loc : ∀ W : Finset (ℤ × ℤ), ∃ Q ∈ K, good Q ∧ ∃ U : Finset (Finset (ℤ × ℤ)),
      (∀ A ∈ U, IsCopy Q A) ∧ ∀ x ∈ W, ∃! A, A ∈ U ∧ x ∈ A := by
    intro W
    obtain ⟨R,hR,bounds⟩ := PolyPatch.bound W (fun x => max |x.1| |x.2|)
    let r := 2 * R.toNat + W.card + 1
    obtain ⟨n,hn,Q,T,poly,big,small,tile,ct,sparse⟩ := approx r (by unfold r; omega)
    have large : 2 * R ≤ (n : ℤ) := by unfold r at hn; omega
    have size : W.card ≤ r := by unfold r; omega
    obtain ⟨U,cu,ex⟩ := window_cover W T ct R n bounds large
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ size) sparse)
    obtain ⟨a,ha⟩ := poly.1
    have shifted : IsCopy Q (Q.image (· + -a)) := ⟨0,-a,rfl⟩
    exact ⟨_,finite_box poly small ha, ⟨PolyPatch.copy_poly poly shifted,
      by rw [copy_size shifted]; exact big,shift_tiling tile _⟩,
      U,fun A h => same_copies (cu A h) _,ex⟩
  obtain ⟨Q,_,⟨poly,large,tile⟩,cover⟩ := PolyPatch.finite_menu loc
  exact ⟨Q,poly,large,tile,cover⟩

theorem main : H1 → H2 → type_of% @OMA.S_mse_100293_c2.main := by
  intro binary sparse P poly tiled
  by_cases per : ∃ (T : Set (Finset (ℤ × ℤ))) (v : ℤ × ℤ), v ≠ 0 ∧ (∀ A ∈ T, IsCopy P A) ∧
      (∀ x, ∃! A, A ∈ T ∧ x ∈ A) ∧ (∀ A ∈ T, A.image (· + v) ∈ T)
  · obtain ⟨T,v,hv,ct,ex,shift⟩ := per
    exact PolyPatch.periodic_growth poly hv ct ex shift P.card
  by_cases tests : ∀ W : Finset (ℤ × ℤ), ∃ f : (ℤ × ℤ) → Fin 4 × ↥P,
      (∀ x ∈ W, ∀ p : ↥P, f (x + rot90^[(f x).1.val] (p.val - (f x).2.val)) = ((f x).1, p)) ∧
      ∀ a ∈ P, ∀ b ∉ P, Adj a b → ∀ S : Finset (ℤ × ℤ), S ⊆ W →
        ((S.filter (fun x => (f x).2.val = a)).image (fun x =>
          let y := x + rot90^[(f x).1.val] (b - a)
          (((f y).1.val + 4 - (f x).1.val) % 4, (f y).2.val))).card ≤ 2
  · exact low_choices binary poly tiled per (mark_limit tests)
  apply sparse_limit
  refine sparse P poly (PolyPatch.to_windows tiled) ?_ (not_forall.mp tests)
  intro v hv
  by_contra! patches
  obtain ⟨T,ct,ex,shift⟩ := PolyPatch.patch_limit (P := P) (allow := IsCopy P) (v := v)
    (fun _ h => h) patches
  exact per ⟨T,v,hv,ct,ex,shift⟩

end OMA.R_mse_100293_c2_R2
