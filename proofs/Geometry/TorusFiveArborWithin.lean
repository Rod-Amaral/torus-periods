import TorusFiveArborSeven
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem Level.withinAt (H:Level z B C p) (h u:K):
    let N:=populations (design z p)
    within (layout z C h (augment p 2 u) 1) (beam N h u 1) (beam N h u 2):=by
  intro N i v L
  have E:=rowEarly (d:=1) H.site.state H.high h (augment p 2 u) i v L
  have T:=atEntry (d:=1) H.site.state H.high.le h i (augment p 2 u) v L
  have X:=H.far h u 1
  have Y:=H.far h u 2
  have V (g:K):bulk z g (augment p 2 u) 2=27:=packed_bulk (fun i=>H.base.fixed g i u)
  have D:=far_sum z h (augment p 2 u)
  rw [V,V,X,Y] at D
  simp only [roomFor,avail,remain,slack,id,show (1:ℕ)+1=2 from rfl,show (1:ℕ)+2=3 from rfl,
    H.expense,H.fixed u (d:=2) le_rfl (r:=1) (by decide),H.fixed u (d:=2) le_rfl (r:=2)
    (by decide),X,Y] at E T
  have U (a b:ℕ):((27-3*a)/3-b)/3=slot (a+b):=by unfold slot;omega
  rw [U,U] at E
  unfold N
  omega

theorem Level.priceAt (H:Level z B C p) (h u:K)
    (Q:0<unitsFor (design z p h u)):
    let N:=populations (design z p)
    beam N h u 1≤9 ∧ beam N h u 2≤9:=by
  have G:=H.withinAt h u
  have F:=H.sizes h u
  obtain ⟨i,P⟩:∃i:K,0<hits z h i (augment p 2 u) 3:=by
    by_contra! L
    have B:Wing.strip z h p 2 u=0:=sum_eq_zero (s:=univ) (fun i _=>Nat.eq_zero_of_le_zero (L i))
    omega
  have T:=census z h i (augment p 2 u) 1
  obtain ⟨v,V⟩:∃v:K,0<points (layout z C h (augment p 2 u) 1 i v):=by
    by_contra! L
    simp only [layout,nextSize] at L
    rw [sum_eq_zero (fun v _=>Nat.eq_zero_of_le_zero (L v))] at T
    exact P.ne T
  exact raw_bound G V


#print axioms Level.priceAt

end Torus.Pencil.Fuse.Arbor
