import OMAReductions.R_wp_frankl_conjecture_R3_H1_R1

-- Credit: @Amaya12138
/-!
# Incomparable extensions and four-chains above core pairs

Call a pair P,Q in D a core pair when their intersection lies in
every D-row. A key is a row missing a point present in every strict
extension. In a counterexample, every key contains at least 2m+2+t
rows of F, by counting the frequency of that point.

Neither endpoint of a core pair can be a key. Below P, adjoining Q
distinguishes rows within each of N, X and Y. If b counts supersets
of Q and a counts subsets of P in D, this allows at most b rows of N.
X and Y avoid the bottom image, and any shared image is attained by
a D-row below P. Hence P contains at most b + (b-1+a) + a rows of F.
The two intervals in D are disjoint, giving at most 2m-1.

Take a minimal key above P missing some part of Q. It meets Q
outside the core. Avoiding such a point gives another key above P,
incomparable with the first by minimality. Swapping P and Q gives
two more keys. The four form an antichain because the keys on each
side omit part of the opposite endpoint. This works at any height.

Now assume no four-chain starts at P. Below an intermediate R
above P, adjoining P gives only P or R. If P ∪ Q is proper,
take R to be a key missing part of Q. The union with Q already
determines the union with P, according to whether the former lies
below P ∪ Q. The same count as above contradicts the key bound.

Thus P ∪ Q is the top. Suppose P,Q are minimal and the sizes j,o
of their upper intervals satisfy j ≥ o. If j ≤ 4, neither interval
can contain a four-chain because each has incomparable members.
In a four-chain U < V < W < Z in D, adjoining P to U and V then
gives the same row, and likewise for Q, contradicting strictness.

For j ≥ 5 take three intermediate supersets of P. Under each R,
with nR and dR rows from N and D, the two projections give
2m+3+t ≤ nR + 2o + 2dR. Pairwise overlaps lie below P, so the
three nR sum to at most m+1+2o. For two intermediates the dR sum
to at most m+5-j-o, and for the third dR ≤ m+3-j-o. Together
these force m+4j ≤ 4o+8, impossible since m ≥ j+o-1 and j ≥ o.

The second case has no core pair, so in particular at least three
minimal rows are needed to realize the core.
-/
namespace OMA.R_wp_frankl_conjecture_R3_H1_R1_H2_R1
open Classical Finset OMA.R_wp_frankl_conjecture_R3 OMA.R_wp_frankl_conjecture_R3_H1_R1

def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    (∀ L ∈ X, ∀ M ∈ X, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (D.filter fun W => P ⊆ W).card * (D.filter fun W => Q ⊆ W).card) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (∀ K ∈ D, (∃ L ∈ D, L ⊂ K) → (¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K) →
      ∃ W ∈ D, ¬ W ⊆ K ∧ ¬ K ⊆ W) →
    let key := fun A : Set α => ∃ z : α, z ∉ A ∧ ∀ V ∈ D, A ⊂ V → z ∈ V
    (∃ P ∈ D, ∃ Q ∈ D, ∀ W ∈ D, P ∩ Q ⊆ W) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      (F.filter fun H => H ⊆ P).card < 2*m ∧ ¬ key P ∧ ∃ A ∈ D, ∃ B ∈ D, key A ∧ key B ∧ P ⊂ A ∧ P ⊂ B ∧
        ¬ Q ⊆ A ∧ ¬ Q ⊆ B ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      ((∃ H ∈ D, ¬ H ⊆ P ∪ Q) ∨
       ((∀ V ∈ D, V ⊆ P → V = P) ∧ (∀ V ∈ D, V ⊆ Q → V = Q) ∧
        (D.filter fun V => Q ⊆ V).card ≤ (D.filter fun V => P ⊆ V).card)) →
      ∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, P ⊂ U ∧ U ⊂ V ∧ V ⊂ W) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 5 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    X.card + Y.card < 2 ^ (m - 1) + m →
    (∀ L ∈ X, ∀ M ∈ X, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∀ L ∈ Y, ∀ M ∈ Y, (D.filter fun W => M ⊆ W) ⊆ (D.filter fun W => L ⊆ W) → L ⊆ M) →
    (∃ U ∈ D, ∃ V ∈ D, ∃ W ∈ D, ∃ Z ∈ D, U ⊂ V ∧ V ⊂ W ∧ W ⊂ Z) →
    (∀ K ∈ D, (∃ L ∈ D, L ⊂ K) → (¬ ∃ A ∈ D, ∃ B ∈ D, A ⊂ B ∧ B ⊂ K) →
      ∃ W ∈ D, ¬ W ⊆ K ∧ ¬ K ⊆ W) →
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    (∃ U ∈ E, 2 ≤ (N.filter fun C => ¬ C ⊆ U).card ∧
      ((∀ W ∈ E, ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) →
        (∃ A ∈ X, ∃ B ∈ X, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)) ∧
        (∃ A ∈ Y, ∃ B ∈ Y, A ⊂ B ∧ B ⊆ U ∧
          (E.filter fun W => A ⊆ W) = (E.filter fun W => B ⊆ W)))) →
    (∃ P ∈ D, ∃ Q ∈ D, (∃ L ∈ D, L ⊂ P) ∧ (∃ M ∈ D, M ⊂ Q) ∧
      ¬ P ⊆ Q ∧ ¬ Q ⊆ P ∧
      ((∃ W ∈ E, W ⊂ P ∧ W ⊂ Q ∧ ¬ ∃ z : α, z ∉ W ∧ ∀ V ∈ D, W ⊂ V → z ∈ V) ∨
       (∃ W ∈ E, ¬ W ⊆ P ∧ ¬ W ⊆ Q ∧ 2 ≤ (N.filter fun C => ¬ C ⊆ W).card))) →
    (∃ A ∈ D, ∃ B ∈ D, ∃ C ∈ D, ¬ A ⊆ B ∧ ¬ B ⊆ A ∧
      ¬ A ⊆ C ∧ ¬ C ⊆ A ∧ ¬ B ⊆ C ∧ ¬ C ⊆ B) →
    3 ≤ E.card →
    (∀ P ∈ D, ∀ Q ∈ D, ∃ W ∈ E, ¬ P ∩ Q ⊆ W) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R3_H1_R1.H2 := by
  intro h₃ h₄ α F x y m t hc xy big
  let N := F.filter fun A => x ∉ A ∧ y ∉ A
  let X := F.filter fun A => x ∈ A ∧ y ∉ A
  let Y := F.filter fun A => x ∉ A ∧ y ∈ A
  let D := F.filter fun A => x ∈ A ∧ y ∈ A
  intro _ _ _ _ cn cx cy cd left right nl count sx sy bound chain branch _ pairs forks width
  change N.card = m + 1 at cn
  change X.card = m + 1 + t at cx
  change Y.card = m + 1 + t at cy
  change D.card = m at cd
  by_cases found : ∃ P ∈ D, ∃ Q ∈ D, ∀ W ∈ D, P ∩ Q ⊆ W
  case neg =>
    let E := D.filter fun W => ∀ V ∈ D, V ⊆ W → V = W
    have miss : ∀ P ∈ D, ∀ Q ∈ D, ∃ W ∈ E, ¬ P ∩ Q ⊆ W := by
      intro P p Q q
      by_contra n
      apply found
      refine ⟨P,p,Q,q,?_⟩
      intro R r
      obtain ⟨W,w,wr,mw⟩ := descend D R r
      have h : P ∩ Q ⊆ W := by_contra fun b => n ⟨W,mem_filter.mpr ⟨w,mw⟩,b⟩
      exact h.trans wr
    refine h₄ α F x y m t hc xy big cn cx cy cd left right nl count sx sy chain branch pairs forks width ?_ miss
    change 3 ≤ E.card
    obtain ⟨P,p,_⟩ := pairs
    have ep : P ∈ E := p
    have dp := (mem_filter.mp ep).1
    obtain ⟨Q,q,n⟩ := miss P dp P dp
    obtain ⟨W,w,b⟩ := miss P dp Q (mem_filter.mp q).1
    have pq : P ≠ Q := fun e => n (fun _ h => e ▸ h.1)
    have pw : P ≠ W := fun e => b (fun _ h => e ▸ h.1)
    have qw : Q ≠ W := fun e => b (fun _ h => e ▸ h.2)
    have a := card_le_card (show ({P,Q,W} : Finset (Set α)) ⊆ E from
      insert_subset ep (insert_subset q (singleton_subset_iff.mpr w)))
    simpa [pq,pw,qw] using a
  by_contra bad
  have rare : ∀ z : α, z ≠ x → z ≠ y → (F.filter fun A => z ∈ A).card ≤ 2*m+1+t := by
    intro z zx zy
    have h : ¬ 2*m+2+t ≤ (F.filter fun A => z ∈ A).card := fun ge => bad ⟨z,zx,zy,ge⟩
    omega
  have act : ∀ W ∈ D, ∀ A ∈ F, W ∪ A ∈ D := by
    intro W hw A ha
    obtain ⟨fw,xw,yw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hc W fw A ha,Or.inl xw,Or.inl yw⟩
  let hits := fun (S : Finset (Set α)) (K : Set α) => S.filter fun A => A ⊆ K
  have offCore : ∀ A ∈ N, ∀ z ∈ A, ¬ ∀ R ∈ D, z ∈ R := by
    intro A na z za both
    obtain ⟨fa,xa,ya⟩ := mem_filter.mp na
    have dis : Disjoint X Y := disjoint_left.mpr fun _ a b =>
      (mem_filter.mp b).2.1 (mem_filter.mp a).2.1
    have sub : X ∪ Y ⊆ F.filter fun B => z ∈ B := by
      intro B hb
      have freq := rare z (fun e => xa (e ▸ za)) (fun e => ya (e ▸ za))
      have forced : ∀ C ∈ F, x ∈ C → y ∈ C → z ∈ C := by
        intro C fc xc yc
        exact both C (mem_filter.mpr ⟨fc,xc,yc⟩)
      rcases mem_union.mp hb with xb|yb
      · obtain ⟨fb,xB,yB⟩ := mem_filter.mp xb
        refine mem_filter.mpr ⟨fb,?_⟩
        by_contra n
        have le : Y ∪ D ⊆ F.filter fun C => z ∈ C := by
          intro C hC
          rcases mem_union.mp hC with a|a
          · obtain ⟨fc,_,yc⟩ := mem_filter.mp a
            exact mem_filter.mpr ⟨fc,(forced _ (hc B fb C fc) (Or.inl xB) (Or.inr yc)).resolve_left n⟩
          obtain ⟨fc,xc,yc⟩ := mem_filter.mp a
          exact mem_filter.mpr ⟨fc,forced C fc xc yc⟩
        have strict : Y ∪ D ⊂ F.filter fun C => z ∈ C := ⟨le,fun k =>
          (mem_union.mp (k (mem_filter.mpr ⟨fa,za⟩))).elim
            (fun h => ya (mem_filter.mp h).2.2) (fun h => xa (mem_filter.mp h).2.1)⟩
        have high := card_lt_card strict
        rw [card_union_of_disjoint (disjoint_left.mpr fun _ a b =>
          (mem_filter.mp a).2.1 (mem_filter.mp b).2.1)] at high
        omega
      obtain ⟨fb,xB,yB⟩ := mem_filter.mp yb
      refine mem_filter.mpr ⟨fb,?_⟩
      by_contra n
      have le : X ∪ D ⊆ F.filter fun C => z ∈ C := by
        intro C hC
        rcases mem_union.mp hC with a|a
        · obtain ⟨fc,xc,_⟩ := mem_filter.mp a
          exact mem_filter.mpr ⟨fc,(forced _ (hc B fb C fc) (Or.inr xc) (Or.inl yB)).resolve_left n⟩
        obtain ⟨fc,xc,yc⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨fc,forced C fc xc yc⟩
      have strict : X ∪ D ⊂ F.filter fun C => z ∈ C := ⟨le,fun k =>
        (mem_union.mp (k (mem_filter.mpr ⟨fa,za⟩))).elim
          (fun h => xa (mem_filter.mp h).2.1) (fun h => xa (mem_filter.mp h).2.1)⟩
      have high := card_lt_card strict
      rw [card_union_of_disjoint (disjoint_left.mpr fun _ a b =>
        (mem_filter.mp a).2.2 (mem_filter.mp b).2.2)] at high
      omega
    have high := card_le_card sub
    rw [card_union_of_disjoint dis] at high
    have := rare z (fun e => xa (e ▸ za)) (fun e => ya (e ▸ za))
    omega
  have split : ∀ S : Finset (Set α), S.card = (S.filter fun A => x ∈ A ∧ y ∈ A).card +
      (S.filter fun A => x ∈ A ∧ y ∉ A).card + ((S.filter fun A => x ∉ A ∧ y ∈ A).card +
      (S.filter fun A => x ∉ A ∧ y ∉ A).card) := by
    intro S
    have h := card_filter_add_card_filter_not (s := S) (fun A => x ∈ A)
    have a := card_filter_add_card_filter_not (s := S.filter fun A => x ∈ A) (fun A => y ∈ A)
    have b := card_filter_add_card_filter_not (s := S.filter fun A => x ∉ A) (fun A => y ∈ A)
    simp only [filter_filter] at a b
    rw [a,b,h]
  have tot : F.card = D.card + X.card + (Y.card + N.card) := split F
  have freq : ∀ K ∈ D, ∀ z : α, z ∉ K → (∀ R ∈ D, K ⊂ R → z ∈ R) →
      2*m+2+t ≤ (hits F K).card := by
    intro K dk z zk sep
    have low := rare z (fun e => zk (e.symm ▸ (mem_filter.mp dk).2.1))
      (fun e => zk (e.symm ▸ (mem_filter.mp dk).2.2))
    have out : F.filter (fun A => ¬ A ⊆ K) ⊆ F.filter fun A => z ∈ A := by
      intro A ha
      obtain ⟨fa,ak⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨fa,(sep _ (act K dk A fa)
        ⟨Set.subset_union_left,fun h => ak (fun _ a => h (Or.inr a))⟩).resolve_left zk⟩
    have := card_le_card out
    have all := card_filter_add_card_filter_not (s := F) (fun A => A ⊆ K)
    change (hits F K).card + _ = F.card at all
    omega
  let key := fun A : Set α => ∃ z : α, z ∉ A ∧ ∀ V ∈ D, A ⊂ V → z ∈ V
  obtain ⟨T,ht,top⟩ := top_row D (card_pos.mp (by omega))
    (fun W hw A ha => act W hw A (mem_filter.mp ha).1)
  have localBound : ∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      ∀ R, ∀ Z : Finset (Set α × Set α), (P,Q) ∈ Z →
      (∀ H ∈ F, H ⊆ R → (P ∪ H,Q ∪ H) ∈ Z) →
      (hits F R).card + 1 ≤ (hits N R).card + Z.card + 2*(hits D R).card ∧
      (hits N R).card ≤ Z.card := by
    intro P _ Q _ core
    have coreInj : ∀ A, (∀ R ∈ D, A ⊆ R) → ∀ S : Finset (Set α),
        (∀ L ∈ S, ∀ M ∈ S, (D.filter fun R => M ⊆ R) ⊆ (D.filter fun R => L ⊆ R) → L ⊆ M) →
        Set.InjOn (fun B => A ∪ B) (↑S : Set (Set α)) := by
      intro A e S r
      have le : ∀ B ∈ S, ∀ G ∈ S, A ∪ B = A ∪ G → B ⊆ G := by
        intro B b G g u
        apply r B b G g
        intro R h
        obtain ⟨dr,gr⟩ := mem_filter.mp h
        have br : A ∪ B ⊆ R := by rw [u]; exact Set.union_subset_iff.mpr ⟨e R dr,gr⟩
        exact mem_filter.mpr ⟨dr,fun _ a => br (Or.inr a)⟩
      exact fun B b G g u => Set.Subset.antisymm (le B b G g u) (le G g B b u.symm)
    let g := fun R : Set α => (P ∪ R,Q ∪ R)
    have le : ∀ H G, g H = g G → ∀ R ∈ D, G ⊆ R → H ⊆ R := by
      intro H G e R dr gr z zh
      have u : P ∪ H = P ∪ G := congrArg Prod.fst e
      have v : Q ∪ H = Q ∪ G := congrArg Prod.snd e
      by_contra n
      have a : z ∈ P ∪ G := u ▸ (show z ∈ P ∪ H from Or.inr zh)
      have b : z ∈ Q ∪ G := v ▸ (show z ∈ Q ∪ H from Or.inr zh)
      have ng : z ∉ G := fun x => n (gr x)
      exact n (core R dr ⟨a.resolve_right ng,b.resolve_right ng⟩)
    have inj : ∀ S : Finset (Set α),
        (∀ H ∈ S, ∀ G ∈ S, (D.filter fun R => G ⊆ R) ⊆ (D.filter fun R => H ⊆ R) → H ⊆ G) →
        (S.image g).card = S.card := by
      intro S ref
      have step : ∀ H ∈ S, ∀ G ∈ S, g H = g G → H ⊆ G := by
        intro H h G j e
        apply ref H h G j
        intro R r
        obtain ⟨d,u⟩ := mem_filter.mp r
        exact mem_filter.mpr ⟨d,le H G e R d u⟩
      exact card_image_iff.mpr fun H h G j e =>
        Set.Subset.antisymm (step H h G j e) (step G j H h e.symm)
    have side : ∀ R, ∀ Z : Finset (Set α × Set α), (P,Q) ∈ Z →
        (∀ H ∈ F, H ⊆ R → g H ∈ Z) →
        (hits F R).card + 1 ≤ (hits N R).card + Z.card + 2*(hits D R).card ∧
        (hits N R).card ≤ Z.card := by
      intro R Z z maps
      have both : (hits X R).image g ∩ (hits Y R).image g ⊆ (hits D R).image g := by
        intro r hr
        obtain ⟨a,b⟩ := mem_inter.mp hr
        obtain ⟨H,h,rfl⟩ := mem_image.mp a
        obtain ⟨G,j,e⟩ := mem_image.mp b
        obtain ⟨xh',hr'⟩ := mem_filter.mp h
        obtain ⟨yj,gr'⟩ := mem_filter.mp j
        obtain ⟨fh,xh,_⟩ := mem_filter.mp xh'
        obtain ⟨fg,_,yg⟩ := mem_filter.mp yj
        have same : ∀ R : Set α, R ∪ G = R ∪ H → R ∪ (H ∪ G) = R ∪ H := by
          intro R a
          rw [← Set.union_assoc,← a,Set.union_assoc,Set.union_self]
        exact mem_image.mpr ⟨H ∪ G,mem_filter.mpr ⟨mem_filter.mpr ⟨hc H fh G fg,Or.inl xh,Or.inr yg⟩,Set.union_subset_iff.mpr ⟨hr',gr'⟩⟩,
          Prod.ext (same P (congrArg Prod.fst e)) (same Q (congrArg Prod.snd e))⟩

      have sub : (hits X R).image g ∪ (hits Y R).image g ⊆ Z.erase (P,Q) := by
        intro u hu
        rw [← image_union] at hu
        obtain ⟨H,h,rfl⟩ := mem_image.mp hu
        have fh : H ∈ hits F R := by
          rcases mem_union.mp h with v|v
          · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp v).1).1,(mem_filter.mp v).2⟩
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp v).1).1,(mem_filter.mp v).2⟩
        refine mem_erase.mpr ⟨?_,maps H (mem_filter.mp fh).1 (mem_filter.mp fh).2⟩
        intro e
        have p : P ∪ H = P := congrArg Prod.fst e
        have q : Q ∪ H = Q := congrArg Prod.snd e
        have co : ∀ V ∈ D, H ⊆ V := by
          intro V d i hi
          apply core V d
          exact ⟨p ▸ (show i ∈ P ∪ H from Or.inr hi),q ▸ (show i ∈ Q ∪ H from Or.inr hi)⟩
        rcases mem_union.mp h with v|v
        · exact left H (mem_filter.mp v).1 (coreInj H co Y sy)
        apply right H (mem_filter.mp v).1
        intro B b G j u
        change B ∪ H = G ∪ H at u
        rw [Set.union_comm B,Set.union_comm G] at u
        exact coreInj H co X sx b j u
      have nn : (hits N R).card ≤ Z.card := by
        have ni : ((hits N R).image g).card = (hits N R).card := by
          apply inj
          intro H h G j sub i hi
          obtain ⟨nh,_⟩ := mem_filter.mp h
          obtain ⟨ng,_⟩ := mem_filter.mp j
          by_contra ng'
          apply offCore H nh i hi
          intro V d
          have u := sub (mem_filter.mpr ⟨act V d G (mem_filter.mp ng).1,Set.subset_union_right⟩)
          exact ((mem_filter.mp u).2 hi).resolve_right ng'
        rw [← ni]
        apply card_le_card
        intro v hv
        obtain ⟨H,h,rfl⟩ := mem_image.mp hv
        obtain ⟨nh,hr⟩ := mem_filter.mp h
        exact maps H (mem_filter.mp nh).1 hr
      refine ⟨?_,nn⟩
      have := inj (hits X R) (fun H h G j => sx H (mem_filter.mp h).1 G (mem_filter.mp j).1)
      have := inj (hits Y R) (fun H h G j => sy H (mem_filter.mp h).1 G (mem_filter.mp j).1)
      have := card_union_add_card_inter ((hits X R).image g) ((hits Y R).image g)
      have := card_le_card sub
      have := card_erase_add_one z
      have := card_le_card both
      have := card_image_le (f := g) (s := hits D R)
      have inside : (hits F R).card = (hits D R).card + (hits X R).card +
          ((hits Y R).card + (hits N R).card) := by
        simpa only [hits,D,X,Y,N,filter_filter,and_comm,and_assoc] using split (hits F R)
      omega
    exact side
  have notKey : ∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) → (hits F P).card < 2*m ∧ ¬ key P := by
    intro P dp Q dq core
    let O := D.filter fun R => Q ⊆ R
    have oq : Q ∈ O := mem_filter.mpr ⟨dq,Set.Subset.rfl⟩
    have dis : Disjoint (hits D P) O := by
      apply disjoint_left.mpr
      intro R r h
      have qp : Q ⊆ P := fun _ i => (mem_filter.mp r).2 ((mem_filter.mp h).2 i)
      exact nl Q dq (fun W w _ i => core W w ⟨qp i,i⟩)
    have size := card_le_card (show hits D P ∪ O ⊆ D from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis] at size
    have side := localBound P dp Q dq core
    have a := side P (({P} : Finset (Set α)) ×ˢ O) (mem_product.mpr ⟨mem_singleton_self _,oq⟩)
      (fun H h hp => mem_product.mpr ⟨mem_singleton.mpr (Set.union_eq_self_of_subset_right hp),
        mem_filter.mpr ⟨act Q dq H h,Set.subset_union_left⟩⟩)
    rw [card_product,card_singleton,one_mul] at a
    have cap : (hits F P).card < 2*m := by omega
    refine ⟨cap,?_⟩
    rintro ⟨z,nz,hi⟩
    have rich := freq P dp z nz hi
    omega
  have avoid : ∀ P ∈ D, ∀ z : α, z ∉ P → ∃ A ∈ D, P ⊆ A ∧ key A ∧ z ∉ A := by
    intro P dp z n
    let S := D.filter fun A => P ⊆ A ∧ z ∉ A
    obtain ⟨A,h,maxA⟩ := S.exists_max_image (fun V => (hits D V).card) ⟨P,mem_filter.mpr ⟨dp,Set.Subset.rfl,n⟩⟩
    obtain ⟨da,pa,za⟩ := mem_filter.mp h
    refine ⟨A,da,pa,⟨z,za,?_⟩,za⟩
    intro V dv av
    by_contra zv
    have le := maxA V (mem_filter.mpr ⟨dv,pa.trans av.1,zv⟩)
    apply av.2
    have u : hits D V ⊆ hits D A := by
      rw [eq_of_subset_of_card_le (show hits D A ⊆ hits D V from fun H h =>
        mem_filter.mpr ⟨(mem_filter.mp h).1,fun _ i => av.1 ((mem_filter.mp h).2 i)⟩) le]
    exact (mem_filter.mp (u (mem_filter.mpr ⟨dv,Set.Subset.rfl⟩))).2
  have keys : ∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      (hits F P).card < 2*m ∧ ¬ key P ∧ ∃ A ∈ D, ∃ B ∈ D, key A ∧ key B ∧ P ⊂ A ∧ P ⊂ B ∧
        ¬ Q ⊆ A ∧ ¬ Q ⊆ B ∧ ¬ A ⊆ B ∧ ¬ B ⊆ A := by
    intro P dp Q dq core
    obtain ⟨cap,nk⟩ := notKey P dp Q dq core
    refine ⟨cap,nk,?_⟩
    have qp : ¬ Q ⊆ P := fun h => nl Q dq (fun W w _ i => core W w ⟨h i,i⟩)
    obtain ⟨z,zq,zp⟩ := Set.not_subset.mp qp
    obtain ⟨K,dk,pk,k,zk⟩ := avoid P dp z zp
    let S := D.filter fun A => P ⊆ A ∧ key A ∧ ¬ Q ⊆ A
    obtain ⟨A,a,minA⟩ := S.exists_min_image (fun V => (hits D V).card) ⟨K,mem_filter.mpr ⟨dk,pk,k,fun h => zk (h zq)⟩⟩
    obtain ⟨da,pa,ka,qa⟩ := mem_filter.mp a
    obtain ⟨W,dw,n⟩ : ∃ W ∈ D, ¬ A ∩ Q ⊆ W := by
      by_contra h
      exact (notKey A da Q dq (fun W w => by_contra fun u => h ⟨W,w,u⟩)).2 ka
    obtain ⟨i,⟨ia,iq⟩,iw⟩ := Set.not_subset.mp n
    have ip : i ∉ P := fun h => iw (core W dw ⟨h,iq⟩)
    obtain ⟨B,db,pb,kb,ib⟩ := avoid P dp i ip
    have qb : ¬ Q ⊆ B := fun h => ib (h iq)
    have ab : ¬ A ⊆ B := fun h => ib (h ia)
    exact ⟨A,da,B,db,ka,kb,⟨pa,fun h => ip (h ia)⟩,
      ⟨pb,fun h => nk ((Set.Subset.antisymm h pb) ▸ kb)⟩,qa,qb,ab,
      fun ba => ab (by
        have le := minA B (mem_filter.mpr ⟨db,pb,kb,qb⟩)
        have e := eq_of_subset_of_card_le (show hits D B ⊆ hits D A from fun H h =>
          mem_filter.mpr ⟨(mem_filter.mp h).1,fun _ i => ba ((mem_filter.mp h).2 i)⟩) le
        have h : A ∈ hits D B := by rw [e]; exact mem_filter.mpr ⟨da,Set.Subset.rfl⟩
        exact (mem_filter.mp h).2)⟩
  apply bad
  apply h₃ α F x y m t hc xy big cn cx cy cd left right nl count sx sy bound chain branch found keys
  intro P dp Q dq core cases
  let J := D.filter fun R => P ⊆ R
  let O := D.filter fun R => Q ⊆ R
  have jp : P ∈ J := mem_filter.mpr ⟨dp,Set.Subset.rfl⟩
  have oq : Q ∈ O := mem_filter.mpr ⟨dq,Set.Subset.rfl⟩
  have jt : T ∈ J := mem_filter.mpr ⟨ht,top P dp⟩
  have side := localBound P dp Q dq core
  have rev : ∀ R ∈ D, Q ∩ P ⊆ R := by rw [Set.inter_comm]; exact core
  by_contra height
  let I := (J.erase P).erase T
  have mid : ∀ R ∈ I, R ∈ D ∧ P ⊂ R ∧ R ⊂ T := by
    intro R r
    obtain ⟨rt,h⟩ := mem_erase.mp r
    obtain ⟨rp,j⟩ := mem_erase.mp h
    obtain ⟨d,p⟩ := mem_filter.mp j
    exact ⟨d,⟨p,fun a => rp (Set.Subset.antisymm a p)⟩,
      top R d,fun a => rt (Set.Subset.antisymm (top R d) a)⟩
  have dich : ∀ R ∈ I, ∀ H ∈ F, H ⊆ R → P ∪ H ∈ ({P,R} : Finset (Set α)) := by
    intro R r H h hr
    rw [mem_insert,mem_singleton]
    by_cases e : P ∪ H = P
    · exact Or.inl e
    have sub := Set.union_subset_iff.mpr ⟨(mid R r).2.1.1,hr⟩
    exact Or.inr (Set.Subset.antisymm sub (by_contra fun n => height
      ⟨_,act P dp H h,R,(mid R r).1,T,ht,⟨Set.subset_union_left,
        fun u => e (Set.Subset.antisymm u Set.subset_union_left)⟩,⟨sub,n⟩,(mid R r).2.2⟩))
  have cover : T ⊆ P ∪ Q := by
    by_contra n
    obtain ⟨_,_,K,dk,_,_,keyK,_,pk,_,qk,_⟩ := keys P dp Q dq core
    have k : K ∈ I := mem_erase.mpr ⟨fun e => qk (e.symm ▸ top Q dq),
      mem_erase.mpr ⟨fun e => pk.2 e.subset,mem_filter.mpr ⟨dk,pk.1⟩⟩⟩
    let f := fun R : Set α => (if R ⊆ P ∪ Q then P else K,R)
    have bot : (P,Q) ∈ O.image f := mem_image.mpr ⟨Q,oq,by simp [f,Set.subset_union_right]⟩
    have bound := side K (O.image f) bot (by
      intro H h hk
      refine mem_image.mpr ⟨Q ∪ H,mem_filter.mpr ⟨act Q dq H h,Set.subset_union_left⟩,?_⟩
      have a := dich K k H h hk
      rw [mem_insert,mem_singleton] at a
      unfold f
      split
      next c =>
        have u : P ∪ H ⊆ P ∪ Q := Set.union_subset_iff.mpr
          ⟨Set.subset_union_left,fun _ i => c (Or.inr i)⟩
        have e : P ∪ H = P := by
          rcases a with e|e
          · exact e
          rw [e] at u
          exact False.elim (height ⟨K,dk,_,act P dp Q (mem_filter.mp dq).1,T,ht,pk,
            ⟨u,fun w => qk (fun _ i => w (Or.inr i))⟩,top _ (act P dp Q (mem_filter.mp dq).1),n⟩)
        rw [e]
      next c =>
        have e : P ∪ H = K := a.resolve_left (fun e => c (Set.union_subset_iff.mpr
          ⟨Set.subset_union_right,fun _ i => Or.inl (e ▸ (show _ ∈ P ∪ H from Or.inr i))⟩))
        rw [e])
    have dis : Disjoint (hits D K) O := disjoint_left.mpr fun _ h j =>
      qk (fun _ i => (mem_filter.mp h).2 ((mem_filter.mp j).2 i))
    have size := card_le_card (show hits D K ∪ O ⊆ D from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis] at size
    obtain ⟨z,zk,above⟩ := keyK
    have := freq K dk z zk above
    have := card_image_le (f := f) (s := O)
    omega
  obtain ⟨ep,eq,order⟩ := cases.resolve_left (by
    rintro ⟨H,h,n⟩
    exact n ((top H h).trans cover))
  change O.card ≤ J.card at order
  have five : 5 ≤ J.card := by
    by_contra n
    have short : ∀ A ∈ D, ∀ B ∈ D, (∀ R ∈ D, A ∩ B ⊆ R) →
        (D.filter fun H => A ⊆ H).card ≤ 4 →
        ∀ U ∈ D, ∀ V ∈ D, ∀ W ∈ D, A ⊂ U → U ⊂ V → V ⊂ W → False := by
      intro A a B b c bound U u V v W w au uv vw
      let S := D.filter fun H => A ⊆ H
      have av : A ⊂ V := ⟨au.1.trans uv.1,fun h => au.2 (uv.1.trans h)⟩
      have uw : U ⊂ W := ⟨uv.1.trans vw.1,fun h => uv.2 (vw.1.trans h)⟩
      have aw : A ⊂ W := ⟨av.1.trans vw.1,fun h => av.2 (vw.1.trans h)⟩
      have sub : ({A,U,V,W} : Finset (Set α)) ⊆ S :=
        insert_subset (mem_filter.mpr ⟨a,Set.Subset.rfl⟩)
          (insert_subset (mem_filter.mpr ⟨u,au.1⟩) (insert_subset (mem_filter.mpr ⟨v,av.1⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨w,aw.1⟩))))
      have e : S = {A,U,V,W} := (eq_of_subset_of_card_le sub (by
        simpa [au.ne,av.ne,aw.ne,uv.ne,uw.ne,vw.ne] using bound)).symm
      have nk := (keys A a B b c).2.1
      obtain ⟨z,zu,za⟩ := Set.not_subset.mp au.2
      apply nk
      refine ⟨z,za,?_⟩
      intro H h ah
      have i : H ∈ S := mem_filter.mpr ⟨h,ah.1⟩
      rw [e,mem_insert,mem_insert,mem_insert,mem_singleton] at i
      rcases i with i|i|i|i
      · exact False.elim (ah.2 i.subset)
      · rw [i]; exact zu
      · rw [i]; exact uv.1 zu
      rw [i]; exact uw.1 zu
    obtain ⟨U,u,V,v,W,w,Z,z,uv,vw,wz⟩ := chain
    have same : ∀ A ∈ D, ∀ B ∈ D, (∀ R ∈ D, A ∩ B ⊆ R) →
        (∀ H ∈ D, H ⊆ A → H = A) → (∀ H ∈ D, H ⊆ B → H = B) →
        (D.filter fun H => A ⊆ H).card ≤ 4 → (D.filter fun H => B ⊆ H).card ≤ 4 →
        V ⊆ A ∪ U := by
      intro A a B b c ma mb ca cb
      have rev' : ∀ R ∈ D, B ∩ A ⊆ R := by rw [Set.inter_comm]; exact c
      have ua : ¬ U ⊆ A := fun h => short A a B b c ca V v W w Z z ((ma U u h) ▸ uv) vw wz
      have bv : ¬ B ⊆ V := by
        intro h
        exact short B b A a rev' cb V v W w Z z
          ⟨h,fun g => uv.2 (g.trans (mb U u (uv.1.trans g)).symm.subset)⟩ vw wz
      have nt : ¬ T ⊆ A ∪ V := by
        intro h
        apply bv
        intro i ib
        rcases h (top B b ib) with ia|iv
        · exact c V v ⟨ia,ib⟩
        exact iv
      by_contra nv
      exact short A a B b c ca _ (act A a U (mem_filter.mp u).1) _ (act A a V (mem_filter.mp v).1) T ht
        ⟨Set.subset_union_left,fun h => ua (fun _ i => h (Or.inr i))⟩
        ⟨Set.union_subset_iff.mpr ⟨Set.subset_union_left,fun _ i => Or.inr (uv.1 i)⟩,
          fun h => nv (fun _ i => h (Or.inr i))⟩
        ⟨top _ (act A a V (mem_filter.mp v).1),nt⟩
    have cj : J.card ≤ 4 := by omega
    have co : O.card ≤ 4 := by omega
    have a := same P dp Q dq core ep eq cj co
    have b := same Q dq P dp rev eq ep co cj
    apply uv.2
    intro i iv
    by_contra ni
    exact ni (core U u ⟨(a iv).resolve_right ni,(b iv).resolve_right ni⟩)
  have u : J ∪ O ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have jo : J.card + O.card ≤ (J ∪ O).card + 1 := by
    have uni : J ∩ O ⊆ {T} := by
      intro R r
      obtain ⟨j,o⟩ := mem_inter.mp r
      exact mem_singleton.mpr (Set.Subset.antisymm (top R (mem_filter.mp j).1)
        (fun _ a => (cover a).elim (fun x => (mem_filter.mp j).2 x) (fun x => (mem_filter.mp o).2 x)))
    have a := card_le_card uni
    rw [card_singleton] at a
    have := card_union_add_card_inter J O
    omega
  have many : 3 ≤ I.card := by
    have tp : T ≠ P := fun e => nl T ht (fun R r =>
      (e.trans (ep R r (fun _ i => e ▸ top R r i)).symm).subset)
    unfold I
    rw [card_erase_of_mem (mem_erase.mpr ⟨tp,jt⟩),card_erase_of_mem jp]
    omega
  obtain ⟨M,hm⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨K,k',L,l',ne⟩ := one_lt_card.mp (show 1 < (I.erase M).card by
    rw [card_erase_of_mem hm]; omega)
  obtain ⟨km,k⟩ := mem_erase.mp k'
  obtain ⟨lm,l⟩ := mem_erase.mp l'
  have high : ∀ R ∈ I, 2*m+3+t ≤ (hits N R).card + 2*O.card + 2*(hits D R).card := by
    intro R r
    obtain ⟨d,p,b⟩ := mid R r
    obtain ⟨z,zt,zk⟩ := Set.not_subset.mp b.2
    have a := freq R d z zk (fun S ds rs => (by_contra fun sz =>
      height ⟨R,d,S,ds,T,ht,p,rs,top S ds,fun tr => sz (tr zt)⟩))
    have c := (side R (({P,R} : Finset (Set α)) ×ˢ O)
      (mem_product.mpr ⟨by simp,oq⟩) (fun H h hr => mem_product.mpr ⟨dich R r H h hr,
        mem_filter.mpr ⟨act Q dq H h,Set.subset_union_left⟩⟩)).1
    have pr : P ≠ R := fun e => p.2 e.symm.subset
    rw [card_product,card_insert_of_notMem (by simpa using pr),card_singleton] at c
    omega
  have common : ∀ H ∈ F, H ⊆ K → H ⊆ L → H ⊆ P := by
    intro H h hk hl
    have a := dich K k H h hk
    have b := dich L l H h hl
    rw [mem_insert,mem_singleton] at a b
    have e : P ∪ H = P := by_contra fun n => ne ((a.resolve_left n).symm.trans (b.resolve_left n))
    exact fun _ i => e ▸ (show _ ∈ P ∪ H from Or.inr i)
  have dc : (hits D K ∩ hits D L).card ≤ 1 := by
    have sub : hits D K ∩ hits D L ⊆ {P} := by
      intro H h
      obtain ⟨a,b⟩ := mem_inter.mp h
      obtain ⟨d,hk⟩ := mem_filter.mp a
      exact mem_singleton.mpr (ep H d
        (common H (mem_filter.mp d).1 hk (mem_filter.mp b).2))
    simpa using card_le_card sub
  have dis : ∀ R ∈ I, ∀ H ∈ hits D R, H ∈ J ∪ O → H = P ∨ H = R := by
    intro R r H h x
    obtain ⟨d,hr⟩ := mem_filter.mp h
    have p : P ⊆ H := by
      rcases mem_union.mp x with j|o
      · exact (mem_filter.mp j).2
      exact False.elim ((mid R r).2.2.2 (fun _ i => (cover i).elim
        (fun y => (mid R r).2.1.1 y) (fun y => hr ((mem_filter.mp o).2 y))))
    have a := dich R r H (mem_filter.mp d).1 hr
    rw [Set.union_eq_self_of_subset_left p,mem_insert,mem_singleton] at a
    exact a
  have ds : (hits D K).card + (hits D L).card + J.card + O.card ≤ m + 5 := by
    have sub : (hits D K ∪ hits D L) ∩ (J ∪ O) ⊆ {P,K,L} := by
      intro H h
      obtain ⟨a,b⟩ := mem_inter.mp h
      rw [mem_insert,mem_insert,mem_singleton]
      rcases mem_union.mp a with c|c
      · exact (dis K k H c b).imp_right Or.inl
      exact (dis L l H c b).imp_right Or.inr
    have a := card_le_card sub
    have := card_insert_le P ({K,L} : Finset (Set α))
    have := card_insert_le K ({L} : Finset (Set α))
    have := card_singleton L
    have := card_union_add_card_inter (hits D K) (hits D L)
    have := card_union_add_card_inter (hits D K ∪ hits D L) (J ∪ O)
    have := card_le_card (show hits D K ∪ hits D L ∪ (J ∪ O) ⊆ D from
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) u)
    omega
  have few : ∀ R ∈ I, (hits D R).card + J.card + O.card ≤ m + 3 := by
    intro R r
    have sub : hits D R ∩ (J ∪ O) ⊆ {P,R} := by
      intro H h
      obtain ⟨a,b⟩ := mem_inter.mp h
      rw [mem_insert,mem_singleton]
      exact dis R r H a b
    have := card_le_card sub
    have := card_insert_le P ({R} : Finset (Set α))
    have := card_singleton R
    have := card_union_add_card_inter (hits D R) (J ∪ O)
    have := card_le_card (show hits D R ∪ (J ∪ O) ⊆ D from union_subset (filter_subset _ _) u)
    omega
  have np : (hits N P).card ≤ O.card := by
    have a := (side P (({P} : Finset (Set α)) ×ˢ O) (mem_product.mpr ⟨mem_singleton_self _,oq⟩)
      (fun H h hp => mem_product.mpr ⟨mem_singleton.mpr (Set.union_eq_self_of_subset_right hp),
        mem_filter.mpr ⟨act Q dq H h,Set.subset_union_left⟩⟩)).2
    simpa only [card_product,card_singleton,one_mul] using a
  have nc : hits N K ∩ hits N L ⊆ hits N P := by
    intro H h
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨n,hk⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨n,common H (mem_filter.mp n).1 hk (mem_filter.mp b).2⟩
  have third : (hits N K ∪ hits N L) ∩ hits N M ⊆ hits N P := by
    intro H h
    obtain ⟨x,y⟩ := mem_inter.mp h
    obtain ⟨nh,hm'⟩ := mem_filter.mp y
    refine mem_filter.mpr ⟨nh,?_⟩
    have fh := (mem_filter.mp nh).1
    have a := dich M hm H fh hm'
    rw [mem_insert,mem_singleton] at a
    have e : P ∪ H = P := by
      by_contra n
      rcases mem_union.mp x with p|p
      · have b := dich K k H fh (mem_filter.mp p).2
        rw [mem_insert,mem_singleton] at b
        exact km ((b.resolve_left n).symm.trans (a.resolve_left n))
      have b := dich L l H fh (mem_filter.mp p).2
      rw [mem_insert,mem_singleton] at b
      exact lm ((b.resolve_left n).symm.trans (a.resolve_left n))
    exact fun _ i => e ▸ (show _ ∈ P ∪ H from Or.inr i)
  have hk := high K k
  have hl := high L l
  have hM := high M hm
  have fm := few M hm
  have := card_le_card u
  have := card_le_card nc
  have := card_le_card third
  have := card_union_add_card_inter (hits N K) (hits N L)
  have := card_union_add_card_inter (hits N K ∪ hits N L) (hits N M)
  have := card_le_card (show hits N K ∪ hits N L ∪ hits N M ⊆ N from
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _))
  omega

end OMA.R_wp_frankl_conjecture_R3_H1_R1_H2_R1
