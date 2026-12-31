import OMAStatements.S_mse_100293_c2

-- Reduction mse-100293-c2.R1
-- Credit: @minimumnz
-- Source: https://math.stackexchange.com/questions/100293/tiling-with-polyominos
-- Corrected statement in the LTS catalogue, original formalization by @Genbox.
-- Henry and N. S. in the source discussion point to periodicity. For the
-- finite-state principle behind cutting strips, compare J. Kari, lecture 11
-- https://users.utu.fi/jkari/wp-content/uploads/sites/1251/2023/09/lecture-11.pdf
-- and https://math.stackexchange.com/questions/3220116 .
-- H1 is a special case of Bhattacharya, https://arxiv.org/abs/1602.05738
-- (also Greenfeld and Tao, https://arxiv.org/abs/2010.03254).
-- All Lean proofs here are new, using Mathlib including Rado selection.
--
-- One nonzero period in even one exact cover suffices. Mark each cell by
-- its tile relative to that cell. Match two finite profiles, repeat a strip,
-- and grow a connected lift of one representative of each residue without
-- ever cutting a tile. This gives whole square progressions of patch areas.
-- Compactness then isolates the remaining case in terms of finite windows.

open OMA.S_mse_100293_c2 Finset Relation Function

namespace OMA.R_mse_100293_c2_R1

/-- Translation-only periodicity in dimension two, restricted to polyominoes.
It suffices that one tiling has one nonzero period. -/
def H1 : Prop :=
  ∀ P : (Finset (ℤ × ℤ)), IsPolyomino P →
    (∃ T : Set (Finset (ℤ × ℤ)), (∀ A ∈ T, ∃ w : (ℤ × ℤ), A = P.image (· + w)) ∧
      ∀ c, ∃! A, A ∈ T ∧ c ∈ A) →
    ∃ (T : Set (Finset (ℤ × ℤ))) (v : (ℤ × ℤ)), v ≠ 0 ∧
      (∀ A ∈ T, ∃ w : (ℤ × ℤ), A = P.image (· + w)) ∧
      (∀ c, ∃! A, A ∈ T ∧ c ∈ A) ∧ (∀ A ∈ T, A.image (· + v) ∈ T)

/-- Finite-window problem. Copies may protrude and only cells of W are tested.
All windows can be covered, some window rules out translates alone, and for
each nonzero v some window rules out matching across v. Find a finite menu
of larger patches so that each test window works for *some* member. -/
def H2 : Prop :=
  ∀ P : (Finset (ℤ × ℤ)), IsPolyomino P →
    (∀ W : (Finset (ℤ × ℤ)), ∃ T : Finset (Finset (ℤ × ℤ)), (∀ A ∈ T, IsCopy P A) ∧
      ∀ c ∈ W, ∃! A, A ∈ T ∧ c ∈ A) →
    (∃ W : (Finset (ℤ × ℤ)), ¬ ∃ T : Finset (Finset (ℤ × ℤ)),
      (∀ A ∈ T, ∃ w : (ℤ × ℤ), A = P.image (· + w)) ∧
      ∀ c ∈ W, ∃! A, A ∈ T ∧ c ∈ A) →
    (∀ v : (ℤ × ℤ), v ≠ 0 → ∃ W : (Finset (ℤ × ℤ)), ¬ ∃ T : Finset (Finset (ℤ × ℤ)),
      (∀ A ∈ T, IsCopy P A) ∧ (∀ c ∈ W, ∃! A, A ∈ T ∧ c ∈ A) ∧
      (∀ c ∈ W, c + v ∈ W → ∀ A ∈ T, c ∈ A → A.image (· + v) ∈ T)) →
    ∃ K : Finset (Finset (ℤ × ℤ)), ∀ W : (Finset (ℤ × ℤ)), ∃ Q ∈ K,
      (IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q) ∧
      ∃ T : Finset (Finset (ℤ × ℤ)), (∀ A ∈ T, IsCopy Q A) ∧ ∀ c ∈ W, ∃! A, A ∈ T ∧ c ∈ A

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

theorem main : H1 → H2 → type_of% @OMA.S_mse_100293_c2.main := by
  intro translations mixed P poly tiled
  classical
  have trans_copy (A : (Finset (ℤ × ℤ))) (ha : ∃ w : (ℤ × ℤ), A = P.image (· + w)) : IsCopy P A := by
    obtain ⟨w, hw⟩ := ha
    exact ⟨0, w, hw⟩
  by_cases hp : ∃ (T : Set (Finset (ℤ × ℤ))) (v : (ℤ × ℤ)), v ≠ 0 ∧
      (∀ A ∈ T, IsCopy P A) ∧ (∀ c, ∃! A, A ∈ T ∧ c ∈ A) ∧ (∀ A ∈ T, A.image (· + v) ∈ T)
  · obtain ⟨T, v, hv, cp, ex, per⟩ := hp
    exact PolyPatch.periodic_growth poly hv cp ex per P.card
  have h := mixed P poly (PolyPatch.to_windows tiled)
  suffices menu : ∃ K : Finset (Finset (ℤ × ℤ)), ∀ W : (Finset (ℤ × ℤ)), ∃ Q ∈ K,
      (IsPolyomino Q ∧ P.card < Q.card ∧ TilesBy P ↑Q) ∧
      ∃ T : Finset (Finset (ℤ × ℤ)), (∀ A ∈ T, IsCopy Q A) ∧ ∀ c ∈ W, ∃! A, A ∈ T ∧ c ∈ A by
    obtain ⟨K, hK⟩ := menu
    obtain ⟨Q, _, ⟨hq, big, sub⟩, cover⟩ := PolyPatch.finite_menu hK
    exact ⟨Q, hq, big, sub, cover⟩
  apply h
  · by_contra neg
    rw [not_exists] at neg
    have tr := PolyPatch.from_windows trans_copy (fun W => not_not.mp (neg W))
    obtain ⟨T, v, hv, ct, ex, per⟩ := translations P poly tr
    exact hp ⟨T, v, hv, fun A ha => trans_copy _ (ct A ha), ex, per⟩
  · intro v hv
    by_contra neg
    rw [not_exists] at neg
    obtain ⟨T, ct, ex, per⟩ := PolyPatch.patch_limit (P := P) (allow := IsCopy P) (v := v)
      (fun _ ha => ha) (fun W => not_not.mp (neg W))
    exact hp ⟨T, v, hv, ct, ex, per⟩

end OMA.R_mse_100293_c2_R1
