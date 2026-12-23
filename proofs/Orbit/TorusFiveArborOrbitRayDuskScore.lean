import TorusFiveArborOrbitRayDuskFour
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

variable {G:Net α}

variable {f g:α→Fin n} {u:Fin n}

def part (U:Finset α) (f:α→Fin n) (u:Fin n):Finset α:=U.filter fun x=>f x=u

def qty (G:Net α) (U:Finset α) (f:α→Fin n) (x:α) (u:Fin n):ℕ:=
  ((near G U x).filter (fun y=>f y=u)).card

def score (G:Net α) (U:Finset α) (f:α→Fin n):ℕ:=∑x∈U,qty G U f x (f x)

theorem slice (G:Net α) (U:Finset α) (f:α→Fin n) (x:α) (u:Fin n):
    (near G (part U f u) x).card=qty G U f x u:=by
  simp [qty,part,near,filter_filter,and_comm]

theorem qty_sum (G:Net α) (U:Finset α) (f:α→Fin n) (x:α):
    ∑u:Fin n,qty G U f x u=(near G U x).card:=by
  simpa [qty] using sum_card_fiberwise_eq_card_filter (near G U x) univ f

theorem qty_same (H:∀x∈U,f x=g x) (G:Net α) (x:α) (u:Fin n):
    qty G U f x u=qty G U g x u:=by
  apply congrArg Finset.card
  apply filter_congr
  intro y Y
  rw [H _ (neighbors.mp Y).1]

theorem score_same (H:∀x∈U,f x=g x) (G:Net α):score G U f=score G U g:=by
  apply sum_congr rfl
  intro x X
  rw [H _ X,qty_same H]

theorem qty_more (G:Net α) (f:α→Fin n) (X:x∉U) (y:α):
    qty G (insert x U) f y (f y)=qty G U f y (f y)+if G.edge x y ∧ f y=f x then 1 else 0:=by
  have E:G.edge y x ↔ G.edge x y:=⟨G.sym,G.sym⟩
  have F:f x=f y ↔ f y=f x:=eq_comm
  unfold qty near
  rw [filter_filter,filter_filter,filter_insert]
  by_cases V:G.edge x y ∧ f y=f x
  · rw [ite_eq_left V,ite_eq_left (show G.edge y x ∧ f x=f y from ⟨E.mpr V.1,F.mpr V.2⟩)]
    exact card_insert_of_notMem (fun H=>X (mem_filter.mp H).1)
  have D:¬(G.edge y x ∧ f x=f y):=fun h=>V ⟨E.mp h.1,F.mp h.2⟩
  rw [ite_eq_right D,ite_eq_right V,add_zero]

theorem added (G:Net α) (f:α→Fin n) (X:x∉U):
    score G (insert x U) f=score G U f+2*qty G U f x (f x):=by
  unfold score
  rw [sum_insert X]
  simp only [qty_more G f X,sum_add_distrib,G.no,false_and,ite_false,add_zero]
  have E:(∑y∈U,if G.edge x y ∧ f y=f x then 1 else 0)=qty G U f x (f x):=by
    simp [qty,near,filter_filter]
  rw [E]
  omega

end
end Torus.Duplex.Dusk
