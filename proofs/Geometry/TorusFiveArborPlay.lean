import TorusFiveArborCharge
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def Plate (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (u:K):Map':=fun h=>
   let N:=populations (design z p)
   cardId (layout z C h (augment p 2 u) 1) (beam N h u 1) (beam N h u 2)


theorem plateAt (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (u v:K):
   masses (Plate z C p u) h v=Wing.strip z h (augment p 2 u) 3 v:=by
  unfold masses Plate
  rw [card_mass,layoutSize,total_strip]

theorem plateBeam (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (u v r:K):
    farther z h (augment (augment p 2 u) 3 v) 3 r=beam (masses (Plate z C p u)) h v r:=by
  let q:=augment p 2 u
  have P (g s:K):bulk z g (augment (augment q 3 v) 3 s) 4=Wing.strip z g q 3 (v+s):=
    sum_congr rfl fun i _=>hits_eq _ _ _ _ (aug_plus q 3 v s)
  unfold farther Wing.strip beam
  rw [P,P,plateAt,plateAt,←sub_eq_add_neg]


theorem Level.play (H:Level z B C p) (h u v:K):
    let q:=augment p 2 u
    let N:=populations (design z p)
    Plays (score (layout z C h q 1) (beam N h u 1) (beam N h u 2) v)
      (layout z C h (augment q 3 v) 2):=by
  intro q N
  have E:=follows (d:=1) H.site.state H.high.le h (augment p 2 u) v
  have U (a b:ℕ):slack ((27-3*a)/3) b=slot (a+b):=by unfold slot slack;omega
  simp only [avail,show (1:ℕ)+1=2 from rfl, H.fixed u le_rfl (r:=1) (by decide),
    H.fixed u le_rfl (r:=2) (by decide),H.far,U] at E
  exact E

#print axioms Level.play

end Torus.Pencil.Fuse.Arbor
