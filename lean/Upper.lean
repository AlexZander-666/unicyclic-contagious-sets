import Exhaust
import Closure
import Ring
import TreeBound
open SimpleGraph
namespace P268
variable {n : ℕ} {ρ : ℝ} {G : SimpleGraph (Fin n)}

theorem upper (pos : 0 < ρ) (le : ρ ≤ 1) (hu : SingleCycle G) :
    Can ρ G (target (param ρ) n) := by
  obtain ⟨L,O,len,nd,ini,edges⟩ := Cycle.ring hu
  have total : 2*n + 2*L.length = (∑ v,deg G v) + 2*L.length := by
    unfold deg
    rw [degree_total hu]
  obtain ⟨g,r,valid,sz,cover⟩ := decompose hu.1 nd (by intro eq; simp [eq] at len) ini total
  rw [← r] at len nd edges
  obtain ⟨S,bill,work⟩ := Branch.upper (thresh_degree pos le) valid len nd edges cover
  rw [sz] at bill
  exact can_closed.mpr ⟨S,bill,fun A hs cl => work A cl hs⟩

theorem upperTree (hn : 3 ≤ n) (pos : 0 < ρ) (le : ρ ≤ 1) (ht : G.IsTree) :
    Can ρ G (treeTarget (param ρ) n) := by
  classical
  have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  obtain ⟨v,leaf⟩ := ht.exists_vert_degree_one_of_nontrivial
  have dv : deg G v = 1 := by
    rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,leaf]
  have total : 2*n + 0*[v].length = (∑ u,deg G u) + 2*[v].length := by
    simp only [deg,Nat.card_eq_fintype_card,card_neighborSet_eq_degree,
      sum_degrees_eq_twice_card_edges,List.length_cons,List.length_nil]
    have ne := ht.card_edgeFinset
    rw [Fintype.card_fin] at ne
    omega
  obtain ⟨g,r,valid,sz,cover⟩ := decompose (out:=fun _ => []) ht.connected
    (by simp : [v].Nodup) (by simp) (by simp) total
  cases g with
  | nil => simp [Branch.Grove.roots] at r
  | cons z k tail =>
    cases tail with
    | cons => simp [Branch.Grove.roots] at r
    | nil =>
      simp only [Branch.Grove.roots, List.cons.injEq] at r
      obtain ⟨rfl,_⟩ := r
      obtain ⟨fr,vk,_⟩ := valid
      have one := fr.degree
      rw [dv, Nat.add_zero] at one
      obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp one.symm
      have adj := fr.adjacent w (by simp [hw])
      simp only [Branch.Grove.nodes,List.append_nil,List.length_cons] at cover sz
      obtain ⟨S,bill,work⟩ := Branch.treeUpper (thresh_degree pos le) vk hw adj dv cover
      rw [sz] at bill
      exact can_closed.mpr ⟨S,bill,fun A hs cl => work A cl hs⟩
end P268
