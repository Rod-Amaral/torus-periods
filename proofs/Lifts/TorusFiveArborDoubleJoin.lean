import TorusFiveArborDoubleDescend
namespace Torus.Projection.Box.TwoAxes
open Finset Torus.Shear Rigid
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {A B C:Axis ι} {u u₁:A.Play} {v v₁:B.Play} {x y:ℤ}

theorem join (P:Good A B (piece A S x)) (D:0<A.depth)
    (ih:∀T:Finset ι,Good A.next B T → Wins A.next B T):Wins A B S:=by
  let R:=piece A S x
  have choice (t:ℤ):∃W:Finset ι,W⊆part A R t ∧ (t%A.p=t → Single A.next B W):=by
    by_cases K:t%A.p=t
    · obtain ⟨W,H,G⟩:=ih _ (P.descend D K)
      exact ⟨W,H,fun _=>G⟩
    exact ⟨∅,empty_subset _,fun Z=>False.elim (K Z)⟩
  choose W H G using choice
  let V:=R.filter (fun i=>i∈W (A.key i))
  refine ⟨V,(filter_subset _ _).trans (filter_subset _ _),?_⟩
  intro u v
  obtain ⟨w,T⟩:=A.take D x u
  let t:=u.val x%A.p
  have E:both A B V u v=both A.next B (W t) w v:=by
    ext i
    constructor
    · intro I
      obtain ⟨M,U,Z⟩:=mem.mp I
      obtain ⟨L,C⟩:=mem_filter.mp M
      obtain ⟨K,U₁⟩:=(T i (mem_filter.mp L).2).mp U
      rw [K] at C
      exact mem.mpr ⟨C,U₁,Z⟩
    intro I
    obtain ⟨M,U,Z⟩:=mem.mp I
    obtain ⟨L,K⟩:=mem_filter.mp (H t M)
    exact mem.mpr ⟨mem_filter.mpr ⟨L,by rw [K];exact M⟩,
      (T i (mem_filter.mp L).2).mpr ⟨K,U⟩,Z⟩
  rw [E]
  exact G t (Int.emod_emod _ _) w v

#print axioms join

end Torus.Projection.Box.TwoAxes
