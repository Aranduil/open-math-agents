import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1

-- Credit: @kumagi
-- Parallel subdivisions with private terminal leaves.
namespace OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R2

open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
open SimpleGraph SimpleGraph.Walk Sum

/-- Compression bound. The left shadow of B need only be a subgraph of G. -/
def H1 : Prop :=
  ∀ (V W : Type) (G : SimpleGraph V) (B : SimpleGraph (V ⊕ W)),
    (∀ x y, ¬ B.Adj (inl x) (inl y)) →
    (∀ x y, ¬ B.Adj (inr x) (inr y)) →
    (∀ x y w, x ≠ y → B.Adj (inl x) (inr w) → B.Adj (inl y) (inr w) → G.Adj x y) →
    ∀ {a b : V} (p : G.Walk a b), IsLongestPath p →
      ∀ {s t} (q : B.Walk s t), q.IsPath → q.length ≤ 2 * p.length + 2

/-- The remaining intersection question only concerns bipartite graphs with
right degrees at most two. The three paths are pairwise disjoint on the entire
right shore (in particular edge-disjoint), and all six ends are leaves there. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (B : SimpleGraph (V ⊕ W)), B.Connected →
    (∀ x y, ¬ B.Adj (inl x) (inl y)) →
    (∀ x y, ¬ B.Adj (inr x) (inr y)) →
    (∀ w, ∃ x y : V, ∀ z, B.Adj z (inr w) → z = inl x ∨ z = inl y) →
    (∀ x : V, ∃ t : Fin 6 → W, Function.Injective t ∧
      ∀ i z, B.Adj z (inr (t i)) ↔ z = inl x) →
    ∀ {a b c d e f : W} (P : B.Walk (inr a) (inr b)) (Q : B.Walk (inr c) (inr d))
      (R : B.Walk (inr e) (inr f)),
      IsLongestPath P → IsLongestPath Q → IsLongestPath R →
      [a,b,c,d,e,f].Nodup →
      (∀ w ∈ [a,b,c,d,e,f], ∃! z, B.Adj z (inr w)) →
      (∀ w, inr w ∈ P.support → inr w ∉ Q.support) →
      (∀ w, inr w ∈ Q.support → inr w ∉ R.support) →
      (∀ w, inr w ∈ R.support → inr w ∉ P.support) →
      ∃ x : V, inl x ∈ P.support ∧ inl x ∈ Q.support ∧ inl x ∈ R.support

theorem compression : H1 := by
  intro V W G B hL hR hG a b p hp
  -- Starting on the left loses at most one edge, at the far end.
  have peel (n : ℕ) : ∀ {x : V} {t} (q : B.Walk (inl x) t), q.length = n → q.IsPath →
      ∃ (y : V) (r : G.Walk x y), r.IsPath ∧ n ≤ 2 * r.length + 1 ∧
        ∀ z ∈ r.support, inl z ∈ q.support := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x t q hn hq
      subst n
      cases q with
      | nil => exact ⟨x, nil, by simp, by simp, by simp⟩
      | @cons _ w _ hx q =>
        cases w with
        | inl u => exact (hL _ _ hx).elim
        | inr w =>
          cases q with
          | nil => exact ⟨x, nil, by simp, by simp, by simp⟩
          | @cons _ y _ hy r =>
            cases y with
            | inr u => exact (hR _ _ hy).elim
            | inl y =>
              rw [cons_isPath_iff, cons_isPath_iff] at hq
              have hxy : x ≠ y := by
                rintro rfl
                exact hq.2 (by simp)
              obtain ⟨z, s, hs, hslen, hsinc⟩ :=
                ih r.length (by simp) r rfl hq.1.1
              refine ⟨z, cons (hG x y w hxy hx hy.symm) s, ?_, ?_, ?_⟩
              · exact (cons_isPath_iff _ _).mpr ⟨hs, fun h => hq.2
                  (by simp only [support_cons, List.mem_cons]; exact Or.inr (hsinc x h))⟩
              · simp only [length_cons]
                omega
              · intro u hu
                simp only [support_cons, List.mem_cons] at hu ⊢
                rcases hu with rfl | hu
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (hsinc u hu))
  have leftBound {x : V} {t} (q : B.Walk (inl x) t) (hq : q.IsPath) :
      q.length ≤ 2 * p.length + 1 := by
    obtain ⟨y,r,hr,hlen,_⟩ := peel _ q rfl hq
    have := hp.2 _ _ r hr
    omega
  intro s t q hq
  cases s with
  | inl x => exact (leftBound q hq).trans (by omega)
  | inr w =>
    cases q with
    | nil => simp
    | @cons _ y _ hy r =>
      cases y with
      | inr u => exact (hR _ _ hy).elim
      | inl y =>
        have := leftBound r ((cons_isPath_iff _ _).mp hq).1
        rw [length_cons]
        omega

-- Grow a capped subdivision backwards. A right vertex records its source
-- in its first coordinate, so freshness follows from freshness in the old path.
theorem capped {V : Type} {G : SimpleGraph V}
    (B : SimpleGraph (V ⊕ (V × V × Fin 6)))
    (hB : ∀ x u v i, B.Adj (inl x) (inr (u,v,i)) ↔ x = u ∨ (x = v ∧ G.Adj u v))
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) (i j : Fin 6) (hij : i ≠ j) :
    ∃ P : B.Walk (inr (a,a,i)) (inr (b,b,j)), P.IsPath ∧ P.length = 2*p.length+2 ∧
      (∀ x, inl x ∈ P.support → x ∈ p.support) ∧
      (∀ w, inr w ∈ P.support → w.2.2 = i ∨ w.2.2 = j) := by
  have grow {x y : V} (s : G.Walk x y) (hs : s.IsPath) :
      ∃ S : B.Walk (inl x) (inr (y,y,j)), S.IsPath ∧ S.length = 2*s.length+1 ∧
        (∀ u, inl u ∈ S.support → u ∈ s.support) ∧
        (∀ w, inr w ∈ S.support → w.1 ∈ s.support ∧ w.2.2 = j) := by
    induction s with
    | @nil x =>
      refine ⟨cons ((hB x x x j).mpr (.inl rfl)) nil, ?_, ?_, ?_, ?_⟩
      · simp [cons_isPath_iff]
      · simp
      · simp
      · simp
    | @cons x u y hx s ih =>
      rw [cons_isPath_iff] at hs
      obtain ⟨S,hS,hlen,hL,hR⟩ := ih hs.1
      have hxB := (hB x x u j).mpr (.inl rfl)
      have huB := (hB u x u j).mpr (.inr ⟨rfl,hx⟩)
      refine ⟨cons hxB (cons huB.symm S), ?_, ?_, ?_, ?_⟩
      · rw [cons_isPath_iff, cons_isPath_iff]
        refine ⟨⟨hS, fun hw => hs.2 (hR _ hw).1⟩, ?_⟩
        simpa using (show inl x ∉ S.support from fun h => hs.2 (hL x h))
      · simp only [length_cons]
        omega
      · intro v hv
        simp at hv ⊢
        exact hv.imp_right (hL v)
      · intro w hw
        simp at hw
        rcases hw with rfl | hw
        · exact ⟨by simp, rfl⟩
        · exact ⟨List.mem_cons_of_mem _ (hR _ hw).1, (hR _ hw).2⟩
  obtain ⟨S,hS,hlen,hL,hR⟩ := grow p hp
  refine ⟨cons ((hB a a a i).mpr (.inl rfl)).symm S, ?_, ?_, ?_, ?_⟩
  · exact (cons_isPath_iff _ _).mpr ⟨hS, fun hw => hij (hR _ hw).2⟩
  · rw [length_cons, hlen]
  · simpa using hL
  · intro w hw
    simp at hw
    rcases hw with rfl | hw
    · exact Or.inl rfl
    · exact Or.inr (hR _ hw).2

/-- The same construction works on every connected graph, even if the
three input paths coincide. Compression is proved above. -/
theorem transfer (h1 : H1) (h2 : H2) (V : Type) [Fintype V] (G : SimpleGraph V) (hc : G.Connected)
    {a b c d e f : V} (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f)
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r) :
    ∃ x, x ∈ p.support ∧ x ∈ q.support ∧ x ∈ r.support := by
  let B : SimpleGraph (V ⊕ (V × V × Fin 6)) := {
    Adj := fun s t => match s,t with
      | inl x, inr (u,v,_) | inr (u,v,_), inl x => x = u ∨ (x = v ∧ G.Adj u v)
      | _, _ => False
    symm := by
      constructor
      intro s t
      cases s <;> cases t <;> exact id
    loopless := by
      constructor
      intro s
      cases s <;> exact id }
  have hB : ∀ x u v i, B.Adj (inl x) (inr (u,v,i)) ↔ x = u ∨ (x = v ∧ G.Adj u v) :=
    fun _ _ _ _ => Iff.rfl
  have hL : ∀ x y, ¬ B.Adj (inl x) (inl y) := fun _ _ => id
  have hR : ∀ x y, ¬ B.Adj (inr x) (inr y) := fun _ _ => id
  have hG : ∀ x y w, x ≠ y → B.Adj (inl x) (inr w) → B.Adj (inl y) (inr w) → G.Adj x y := by
    rintro x y ⟨u,v,i⟩ hxy hx hy
    rw [hB] at hx hy
    rcases hx with rfl | ⟨rfl,h⟩ <;> rcases hy with h' | ⟨h',h''⟩ <;>
      subst y <;> first | contradiction | assumption | exact h.symm
  have deg : ∀ w, ∃ x y : V, ∀ z, B.Adj z (inr w) → z = inl x ∨ z = inl y := by
    rintro ⟨u,v,i⟩
    refine ⟨u,v,?_⟩
    rintro (x|w) hz
    · exact ((hB _ _ _ _).mp hz).imp (congrArg inl) (fun h => congrArg inl h.1)
    · exact (hR _ _ hz).elim
  have leaf (x : V) (i : Fin 6) : ∃! z, B.Adj z (inr (x,x,i)) := by
    refine ⟨inl x,(hB _ _ _ _).mpr (.inl rfl),?_⟩
    rintro (y|w) hz
    · exact congrArg inl (((hB _ _ _ _).mp hz).elim id And.left)
    · exact (hR _ _ hz).elim
  have leaves (x : V) : ∃ t : Fin 6 → V × V × Fin 6, Function.Injective t ∧
      ∀ i z, B.Adj z (inr (t i)) ↔ z = inl x := by
    refine ⟨fun i => (x,x,i), fun i j he => congrArg (fun w => w.2.2) he, ?_⟩
    intro i z
    have hx := (hB x x x i).mpr (.inl rfl)
    exact ⟨fun hz => (leaf x i).unique hz hx, fun h => h ▸ hx⟩
  have conn : B.Connected := by
    have old {x y : V} (s : G.Walk x y) : B.Reachable (inl x) (inl y) := by
      induction s with
      | nil => exact .rfl
      | @cons x u y h _ ih =>
        have hx := (hB x x u 0).mpr (.inl rfl)
        have hu := (hB u x u 0).mpr (.inr ⟨rfl,h⟩)
        exact hx.reachable.trans (hu.symm.reachable.trans ih)
    have reach (x : V) : B.Reachable (inl a) (inl x) := (hc a x).elim old
    rw [connected_iff_exists_forall_reachable]
    refine ⟨inl a,?_⟩
    rintro (x|⟨u,v,i⟩)
    · exact reach x
    · exact (reach u).trans ((hB u u v i).mpr (.inl rfl)).reachable
  have longest {x y : V} {s t} (l : G.Walk x y) (hl : IsLongestPath l)
      (L : B.Walk s t) (hpath : L.IsPath) (hlen : L.length = 2*l.length+2) :
      IsLongestPath L := by
    refine ⟨hpath, ?_⟩
    rw [hlen]
    exact fun _ _ T hT => h1 V _ G B hL hR hG l hl T hT
  obtain ⟨P,hP,lenP,incP,tagP⟩ := capped B hB p hp.1 0 1 (by decide)
  obtain ⟨Q,hQ,lenQ,incQ,tagQ⟩ := capped B hB q hq.1 2 3 (by decide)
  obtain ⟨R,hR',lenR,incR,tagR⟩ := capped B hB r hr.1 4 5 (by decide)
  have key := h2 V _ B conn hL hR deg leaves P Q R
    (longest p hp P hP lenP) (longest q hq Q hQ lenQ) (longest r hr R hR' lenR)
  obtain ⟨x,hx,hy,hz⟩ := key (by simp) (by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> exact leaf _ _)
    (by
      intro w hw hw'
      have := tagP w hw
      have := tagQ w hw'
      omega)
    (by
      intro w hw hw'
      have := tagQ w hw
      have := tagR w hw'
      omega)
    (by
      intro w hw hw'
      have := tagR w hw
      have := tagP w hw'
      omega)
  exact ⟨x,incP x hx,incQ x hy,incR x hz⟩

/-- Exact scope of the remaining step. In the reverse direction a common
right vertex would contradict disjointness already for the first two paths. -/
theorem restricted_iff : H2 ↔
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∀ {a b c d e f : V} (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f),
      IsLongestPath p → IsLongestPath q → IsLongestPath r →
      ∃ x, x ∈ p.support ∧ x ∈ q.support ∧ x ∈ r.support := by
  constructor
  · intro h
    exact transfer compression h
  · intro h V W _ _ B hc _ _ _ _ a b c d e f P Q R hp hq hr _ _ hPQ _ _
    obtain ⟨x,hp',hq',hr'⟩ := h _ B hc P Q R hp hq hr
    cases x with
    | inl x => exact ⟨x,hp',hq',hr'⟩
    | inr w => exact (hPQ w hp' hq').elim

theorem main : H1 → H2 → OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1.H2 := by
  intro h1 h2 V _ G hc _ _ a b c d e f p q r hp hq hr
  exact transfer h1 h2 V G hc p q r hp hq hr

end OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R2
