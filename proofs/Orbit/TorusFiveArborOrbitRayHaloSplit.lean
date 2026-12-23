import TorusFiveArborOrbitRayHaloAlign
namespace Torus.Duplex.Ridge.Halo
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


def Together (F:Board q a (b+1) t) (x y:ZMod 2) (i j:Fin t)
    (U:Finset (ZMod q)) (d:ℕ):Prop:=
  ∀u∈U,∀v∈U,F.h (j,y,v) ≡ F.h (i,x,u) [ZMOD (2^d:ℕ)]

theorem Cluster.solid (Z:Cluster F x y P i j R h n s U) (D:d<a-s)
    (H:Together F x y i j U d)
    (I:u∈U) (J:v∈U):
    dig 2 (2^d) (F.h (i,x,u))=dig 2 (2^d) (F.h (i,x,v)):=by
  by_contra G
  let L:=fun z=>U.filter (fun w=>dig 2 (2^d) (F.h (j,y,w))≠dig 2 (2^d) (F.h (i,x,z)))
  have C:U⊆L u ∪ L v:=by
    intro w W
    by_cases M:dig 2 (2^d) (F.h (j,y,w))=dig 2 (2^d) (F.h (i,x,u))
    · exact mem_union_right _ (mem_filter.mpr ⟨W,fun E=>G (M.symm.trans E)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨W,M⟩)
  have B (z) (K:z∈U):(L z).card≤n:=
    Z.diff K (by omega:d<a) (fun w W=>H z K w (mem_filter.mp W).1)
      (fun _ W=>(mem_filter.mp W).2)
  have A:=(card_le_card C).trans ((card_union_le _ _).trans (Nat.add_le_add (B u I) (B v J)))
  have :=Z.thick
  omega

theorem Cluster.lift (Z:Cluster F x y P i j R h n s U) (D:d<a-s)
    (H:Together F x y i j U d):Together F x y i j U (d+1):=by
  intro u I v J
  rw [pow_succ]
  apply advance (H u I v J)
  by_cases E:i=j
  · subst j
    rw [←digitEq (by decide:0<2) D (Z.toCheap.paired v)]
    exact Z.solid D H J I
  by_contra M
  have B (w) (W:w∈U):dig 2 (2^d) (F.h (j,y,w))=dig 2 (2^d) (F.h (j,y,v)):=by
    have L:=Z.signal E D (H w W w W).symm
    have K:=Z.signal E D (H v J v J).symm
    exact digitEq (by decide:0<2) (Nat.lt_succ_self d) (L.symm.trans K)
  have A:=Z.diff I (by omega:d<a) (H u I) (fun w W=>by rw [B w W];exact M)
  have :=Z.thick
  omega

end
end Torus.Duplex.Ridge.Halo
