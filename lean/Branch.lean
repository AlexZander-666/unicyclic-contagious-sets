import Cycle
import Budget
import Activation

/-! A labelled forest with original degrees, one fixed seed list, and simultaneous
closure guarantees. All recursions are on the forest, independently of any ordering
or choice of active vertices in its exterior. -/
namespace P268.Branch

variable {V : Type}

/-- First-child / next-sibling representation. -/
inductive Grove (V : Type) where
  | nil
  | cons (v : V) (kids tail : Grove V)

def Grove.roots : Grove V → List V
  | .nil => []
  | .cons v _ ts => v :: ts.roots

def Grove.nodes : Grove V → List V
  | .nil => []
  | .cons v ks ts => v :: ks.nodes ++ ts.nodes

def Holds (A : V → Prop) (L : List V) := ∀ v ∈ L, A v

@[simp] theorem holds_nil {A : V → Prop} : Holds A [] := by simp [Holds]
@[simp] theorem holds_cons {A : V → Prop} {v : V} {L : List V} :
    Holds A (v :: L) ↔ A v ∧ Holds A L := by simp [Holds]
@[simp] theorem holds_append {A : V → Prop} {L K : List V} :
    Holds A (L ++ K) ↔ Holds A L ∧ Holds A K := by simp [Holds,or_imp,forall_and]

/-- All listed supporters are different in the original graph. -/
structure Frame (adj : V → V → Prop) (d : V → Nat) (e : Nat)
    (v : V) (kids outside : List V) : Prop where
  exterior : outside.length = e
  degree : d v = kids.length + e
  distinct : (kids ++ outside).Nodup
  adjacent : Holds (adj v) (kids ++ outside)

/-- The recursive hypothesis on a supplied decomposition. External neighbors are
the two cycle neighbors at the top level, and the actual parent at every other level. -/
def Valid (adj : V → V → Prop) (d : V → Nat) (e : Nat) (out : V → List V) :
    Grove V → Prop
  | .nil => True
  | .cons v ks ts =>
      Frame adj d e v ks.roots (out v) ∧
      Valid adj d 1 (fun _ => [v]) ks ∧ Valid adj d e out ts

def Closed (adj : V → V → Prop) (τ : V → Nat) (A : V → Prop) :=
  ∀ v, Enough adj τ v A → A v

variable {adj : V → V → Prop} {d : V → Nat} {t : Nat → Nat}
  {x e : Nat} {v : V} {L O E P : List V} {A : V → Prop}

theorem Frame.fire (h : Frame adj d e v L O) (closed : Closed adj (t ∘ d) A)
    (he : E.Sublist L) (hp : P.Sublist O) (ae : Holds A E) (ap : Holds A P)
    (size : t (d v) ≤ E.length + P.length) : A v := by
  apply closed v
  let K := E ++ P
  have sub : K.Sublist (L ++ O) := he.append hp
  have cap : t (d v) ≤ K.length := by simpa [K] using size
  have active : Holds A K := holds_append.mpr ⟨ae,ap⟩
  refine ⟨K.take (t (d v)), ((List.take_sublist _ _).trans sub).nodup h.distinct,
    List.length_take_of_le cap, ?_⟩
  intro u hu
  have hm := (List.take_sublist _ _).subset hu
  exact ⟨h.adjacent u (sub.subset hm), active u hm⟩

/-- A single list S pays the baseline of all the children of p. All members of
E are available without p. Once p is active, the whole forest is active. -/
def ChildPlan (adj : V → V → Prop) (τ : V → Nat) (x : Nat) (p : V) (g : Grove V) :=
  ∃ (E S : List V) (u : Nat), E.Sublist g.roots ∧
    g.roots.length = E.length + u ∧ Forest x E.length u S.length g.nodes.length ∧
    ∀ A, Closed adj τ A → Holds A S → Holds A E ∧ (A p → Holds A g.nodes)

theorem childPlan (h : ∀ d a, a < t d → (x+1)*a < d)
    {g : Grove V} {p : V} (valid : Valid adj d 1 (fun _ => [p]) g) :
    ChildPlan adj (t ∘ d) x p g := by
  induction g generalizing p with
  | nil =>
    exact ⟨[],[],0,.refl _,rfl,.empty,fun _ _ _ => ⟨holds_nil,fun _ => holds_nil⟩⟩
  | cons v ks ts ik it =>
    rw [Valid] at valid
    obtain ⟨fr,vk,vt⟩ := valid
    obtain ⟨E,S,u,se,eq,inside,ak⟩ := ik vk
    obtain ⟨F,T,w,sf,eq',tail,at'⟩ := it vt
    have deg : d v = E.length + u + 1 := by rw [fr.degree,eq]
    by_cases low : t (d v) ≤ E.length
    · refine ⟨v :: F, S ++ T, w, sf.cons_cons _, ?_, ?_, ?_⟩
      · simp only [Grove.roots,List.length_cons]; omega
      · simpa only [Grove.nodes,List.length_append,List.length_cons] using
          Forest.early inside tail
      · intro A cl st
        obtain ⟨s,t'⟩ := holds_append.mp st
        obtain ⟨ae,allk⟩ := ak A cl s
        obtain ⟨af,allt⟩ := at' A cl t'
        have av := fr.fire cl se (List.nil_sublist _) ae holds_nil low
        exact ⟨holds_cons.mpr ⟨av,af⟩, fun ap =>
          holds_append.mpr ⟨holds_cons.mpr ⟨av,allk av⟩,allt ap⟩⟩
    by_cases mid : t (d v) ≤ E.length+1
    · have test := h (d v) E.length (by omega)
      rw [deg] at test
      have bound := childDegree x E.length u 0 (by simpa using test)
      refine ⟨F, S ++ T, w+1, sf.cons _, ?_, ?_, ?_⟩
      · simp only [Grove.roots,List.length_cons]; omega
      · simpa only [Grove.nodes,List.length_append,List.length_cons] using
          Forest.responsive inside tail (by simpa using bound)
      · intro A cl st
        obtain ⟨s,t'⟩ := holds_append.mp st
        obtain ⟨ae,allk⟩ := ak A cl s
        obtain ⟨af,allt⟩ := at' A cl t'
        refine ⟨af, fun ap => ?_⟩
        have av := fr.fire cl se (.refl _) ae (holds_cons.mpr ⟨ap,holds_nil⟩) mid
        exact holds_append.mpr ⟨holds_cons.mpr ⟨av,allk av⟩,allt ap⟩
    · have test := h (d v) (E.length+1) (by omega)
      rw [deg] at test
      have bound := childDegree x E.length u 1 test
      refine ⟨v :: F, (v :: S) ++ T, w, sf.cons_cons _, ?_, ?_, ?_⟩
      · simp only [Grove.roots,List.length_cons]; omega
      · simpa only [Grove.nodes,List.length_append,List.length_cons] using
          Forest.paid inside tail (by rw [Nat.mul_one] at bound; omega)
      · intro A cl st
        obtain ⟨vs,t'⟩ := holds_append.mp st
        obtain ⟨av,s⟩ := holds_cons.mp vs
        obtain ⟨af,allt⟩ := at' A cl t'
        exact ⟨holds_cons.mpr ⟨av,af⟩, fun ap =>
          holds_append.mpr ⟨holds_cons.mpr ⟨av,(ak A cl s).2 av⟩,allt ap⟩⟩

variable {out : V → List V}

/-- Exact labels used by the cycle scheduler. An unavoidable payment at a root
has already been added to the base, and the scheduler sees zero there. -/
inductive Tag (x i j a : Nat) : Nat → Nat → Prop where
  | early : Tag x i j a 0 a
  | one (bound : x*i ≤ j+1) : Tag x i j a 1 a
  | two (bound : x*i + x ≤ j) : Tag x i j a 2 a
  | paid (bound : x*i + x + x + 1 ≤ j) : Tag x i j a 0 (a+1)

theorem Tag.small {i j a r c : Nat} (tag : Tag x i j a r c) : r ≤ 2 := by
  cases tag <;> decide

open Cycle (count)

theorem Tag.prepend {i j a z n r b c : Nat} {xs : List (V × Nat)}
    (tag : Tag x i j a r c) (inside : Forest x i j a z)
    (tail : Blocks x (count xs 0) (count xs 2) (count xs 1) b n) (v : V) :
    Blocks x (count ((v,r) :: xs) 0) (count ((v,r) :: xs) 2)
      (count ((v,r) :: xs) 1) (c+b) (z+1+n) := by
  cases tag with
  | early => simpa [count,List.countP_cons] using Blocks.early inside tail
  | one h => simpa [count,List.countP_cons] using Blocks.one inside tail h
  | two h => simpa [count,List.countP_cons] using Blocks.two inside tail h
  | paid h => simpa [count,List.countP_cons] using Blocks.paid inside tail h

def Ready (out : V → List V) (A : V → Prop) (a : V × Nat) : Prop :=
  ∀ P : List V, P.Sublist (out a.1) → Holds A P → a.2 ≤ P.length → A a.1

theorem rootPlan (h : ∀ d a, a < t d → (x+1)*a < d)
    {ks : Grove V} (fr : Frame adj d 2 v ks.roots (out v))
    (valid : Valid adj d 1 (fun _ => [v]) ks) :
    ∃ (S : List V) (r i j a : Nat), Forest x i j a ks.nodes.length ∧ Tag x i j a r S.length ∧
      ∀ A, Closed adj (t ∘ d) A → Holds A S →
        Ready out A (v,r) ∧ (A v → Holds A ks.nodes) := by
  obtain ⟨E,S,u,se,eq,inside,ak⟩ := childPlan h valid
  have deg : d v = E.length + u + 2 := by rw [fr.degree,eq]
  have make (r : Nat) (hr : t (d v) ≤ E.length + r) (A : V → Prop)
      (cl : Closed adj (t ∘ d) A) (s : Holds A S) :
      Ready out A (v,r) ∧ (A v → Holds A ks.nodes) := by
    obtain ⟨ae,allk⟩ := ak A cl s
    refine ⟨?_,allk⟩
    intro P sp ap len
    change r ≤ P.length at len
    exact fr.fire cl se sp ae ap (by omega)
  by_cases lo : t (d v) ≤ E.length
  · exact ⟨S,0,_,_,_,inside,.early,make 0 lo⟩
  by_cases one : t (d v) ≤ E.length+1
  · have test := h (d v) E.length (by omega)
    rw [deg] at test
    have bound := cycleDegree x E.length u 0 (by simpa using test)
    exact ⟨S,1,_,_,_,inside,.one (by simpa using bound),make 1 one⟩
  by_cases two : t (d v) ≤ E.length+2
  · have test := h (d v) (E.length+1) (by omega)
    rw [deg] at test
    have bound := cycleDegree x E.length u 1 test
    rw [Nat.mul_one] at bound
    exact ⟨S,2,_,_,_,inside,.two (by omega),make 2 two⟩
  · have test := h (d v) (E.length+2) (by omega)
    rw [deg] at test
    have bound := cycleDegree x E.length u 2 test
    rw [Nat.mul_two] at bound
    refine ⟨v :: S,0,_,_,_,inside,.paid (by omega),?_⟩
    intro A cl st
    obtain ⟨av,s⟩ := holds_cons.mp st
    exact ⟨fun _ _ _ _ => av,(ak A cl s).2⟩

/-- A fixed baseline payment and a list with the original order of cycle vertices. -/
def BlockPlan (adj : V → V → Prop) (τ : V → Nat) (x : Nat)
    (out : V → List V) (g : Grove V) :=
  ∃ (xs : List (V × Nat)) (S : List V),
    xs.map Prod.fst = g.roots ∧ (∀ a ∈ xs, a.2 ≤ 2) ∧
    Blocks x (count xs 0) (count xs 2) (count xs 1) S.length g.nodes.length ∧
    ∀ A, Closed adj τ A → Holds A S →
      (∀ a ∈ xs, Ready out A a) ∧ (Holds A g.roots → Holds A g.nodes)

theorem blockPlan (h : ∀ d a, a < t d → (x+1)*a < d)
    {g : Grove V} (valid : Valid adj d 2 out g) :
    BlockPlan adj (t ∘ d) x out g := by
  induction g with
  | nil =>
    refine ⟨[],[],rfl,by simp,.empty,?_⟩
    exact fun _ _ _ => ⟨by simp, fun _ => holds_nil⟩
  | cons v ks ts _ it =>
    rw [Valid] at valid
    obtain ⟨fr,vk,vt⟩ := valid
    obtain ⟨S,r,i,j,a,inside,tag,ak⟩ := rootPlan h fr vk
    obtain ⟨xs,T,roots,small,tail,at'⟩ := it vt
    refine ⟨(v,r) :: xs,S ++ T,?_,?_,?_,?_⟩
    · simp only [List.map_cons,Grove.roots,roots]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact tag.small
      · exact small _ hz
    · simpa only [Grove.nodes,List.length_append,List.length_cons] using
        tag.prepend inside tail v
    · intro A cl st
      obtain ⟨s,t'⟩ := holds_append.mp st
      obtain ⟨vk',allk⟩ := ak A cl s
      obtain ⟨rest,allt⟩ := at' A cl t'
      constructor
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact vk'
        · exact rest _ hz
      · intro ar
        obtain ⟨av,rt⟩ := holds_cons.mp ar
        exact holds_append.mpr ⟨holds_cons.mpr ⟨av,allk av⟩,allt rt⟩

open scoped Classical

theorem readyZero {a : V × Nat} (h : Ready out A a) (zero : a.2 = 0) : A a.1 :=
  h [] (List.nil_sublist _) holds_nil (by simp [zero])

/-- The two active exterior vertices can appear in either order in out. -/
theorem readyPair {a : V × Nat} {u w : V} (h : Ready out A a)
    (hu : u ∈ out a.1) (hw : w ∈ out a.1) (ne : u ≠ w)
    (cap : a.2 ≤ (if A u then 1 else 0) + (if A w then 1 else 0)) : A a.1 := by
  by_cases au : A u
  · by_cases aw : A w
    · let P := (out a.1).filter (fun z => decide (A z))
      have hp : Holds A P := by
        intro z hz
        exact of_decide_eq_true (List.mem_filter.mp hz).2
      have pu : u ∈ P := List.mem_filter.mpr ⟨hu,decide_eq_true au⟩
      have pw : w ∈ P := List.mem_filter.mpr ⟨hw,decide_eq_true aw⟩
      have pl : 2 ≤ P.length := by
        generalize P = Q at pu pw ⊢
        cases Q with
        | nil => simp at pu
        | cons z zs =>
          cases zs with
          | nil => simp at pu pw; exact False.elim (ne (pu.trans pw.symm))
          | cons _ _ => simp
      apply h P List.filter_sublist hp
      simp only [if_pos au,if_pos aw] at cap
      exact Nat.le_trans cap pl
    · apply h [u] (List.singleton_sublist.mpr hu) (holds_cons.mpr ⟨au,holds_nil⟩)
      simpa [au,aw] using cap
  · by_cases aw : A w
    · apply h [w] (List.singleton_sublist.mpr hw) (holds_cons.mpr ⟨aw,holds_nil⟩)
      simpa [au,aw] using cap
    · apply readyZero h
      simpa [au,aw] using cap

theorem counts {xs : List (V × Nat)} (small : ∀ a ∈ xs, a.2 ≤ 2) :
    count xs 0 + count xs 2 + count xs 1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := small a (by simp)
    have hi := ih fun z hz => small z (List.mem_cons_of_mem a hz)
    have cases' : a.2 = 0 ∨ a.2 = 1 ∨ a.2 = 2 := by omega
    unfold count at hi ⊢
    rcases cases' with e | e | e <;> simp [e] <;> omega

theorem costBase (x m k l b : Nat) :
    b + cost x m k l 0 = cost x m k l b := by
  unfold cost
  split
  · simp
  split
  · simp
  split <;> simp

/-- The interface to a decomposition of a unicyclic graph. Every cycle edge
supplies an exterior neighbor to both endpoints. A list is enough for counting
the initial payment, since repeated seeds can be removed without changing closure. -/
theorem upper (h : ∀ d a, a < t d → (x+1)*a < d)
    {g : Grove V} (valid : Valid adj d 2 out g)
    (long : 3 ≤ g.roots.length) (nd : g.roots.Nodup)
    (edges : ∀ u v, Cycle.Edge g.roots u v → u ∈ out v ∧ v ∈ out u)
    (cover : ∀ v, v ∈ g.nodes) :
    ∃ T : List V, T.length ≤ target x g.nodes.length ∧
      ∀ A, Closed adj (t ∘ d) A → Holds A T → ∀ v, A v := by
  obtain ⟨xs,S,roots,small,table,work⟩ := blockPlan h valid
  have len : 3 ≤ xs.length := by simpa only [← roots,List.length_map] using long
  obtain ⟨R,_,_,pay,finish⟩ := Cycle.schedule x xs len small (by rw [roots]; exact nd)
  refine ⟨S ++ R,?_,?_⟩
  · have bill := scheduleBound table (by rw [counts small]; exact len)
    rw [List.length_append]
    rw [← costBase] at bill
    exact Nat.le_trans (Nat.add_le_add_left pay _) bill
  · intro A cl st
    obtain ⟨s,r⟩ := holds_append.mp st
    obtain ⟨ready,done⟩ := work A cl s
    have ring : Cycle.Closed (Cycle.Edge (xs.map Prod.fst)) xs A := by
      rw [roots]
      intro a ha u w eu ew ne cap
      exact readyPair (ready a ha) (edges _ _ eu).1 (edges _ _ ew).2 ne cap
    have all := finish A r (fun a ha => readyZero (ready a ha)) ring
    have ar : Holds A g.roots := by
      rw [← roots]
      intro v hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      exact all a ha
    exact fun v => done ar v (cover v)

end P268.Branch
