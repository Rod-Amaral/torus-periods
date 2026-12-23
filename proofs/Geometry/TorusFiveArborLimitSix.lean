import TorusFiveArborReportSix
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def survives6 (v:Vec) (x y:ℕ):Prop :=
  ∀s t m:ℕ,(v,s,t,m)∈rejects6 →
    (90-(x+y))/3≤m → ((x/3≤s ∧ y/3≤t) ∨ (y/3≤s ∧ x/3≤t)) → False

theorem limit6 (cap:Plan z B C) (g:3<B) (D:paid z C p 3=153)
    (A:bulk z (h+1) p 3=27) (F:bulk z (h-1) p 3=27) (L:0<sheet z p h u):
    survives6 (local6 z C p h u) (fund z C p 3 1 - beam (sheet z p) h u 1)
      (fund z C p 3 2 - beam (sheet z p) h u 2):=by
  let q:=augment p 3 u
  have P:=poolAt (d:=1) cap (by omega) h p u
  have W:=rowEarly (d:=2) cap g h q
  obtain ⟨X,Y⟩:=sheetLimit cap g L
  have T (r:K):fund z C q 3 r=fund z C p 3 r:=sameFund z C 3 r (keep p 1 u).symm
  have G:paid z C q 3=153:=(pay_same z C (keep p 1 u).symm).trans D
  have J:beam (sheet z p) h u 0+beam (sheet z p) h u 1+beam (sheet z p) h u 2=54:=by
    have V:(∑v:K,sheet z p (h+1) v)=27:=(census3 z _ p).trans A
    have Z:(∑v:K,sheet z p (h-1) v)=27:=(census3 z _ p).trans F
    rw [sum3 _ u] at V Z
    simp only [beam,add_zero,sub_zero,(by decide:∀i:K,i+2=i-1) u,(by decide:∀i:K,i-2=i+1) u]
    omega
  have U (r:K):avail z C h q 3 r=(fund z C p 3 r-beam (sheet z p) h u r)/3:=by
    rw [avail,T];unfold q;rw [sheetBeam]
  have V:remain z C h q 3=
      (90-((fund z C p 3 1-beam (sheet z p) h u 1)+(fund z C p 3 2-beam (sheet z p) h u 2)))/3:=by
    rw [remain,pay_next,G,T,T]
    unfold q;rw [sheetBeam];omega
  rw [show (2:ℕ)+1=3 by decide,U,U,V] at W
  rintro s t m R O L
  have K0:=rejects6Sound _ R
  obtain ⟨S,Q⟩:s≤9 ∧ t≤9:=
    (by decide:∀a∈rejects6,a.2.1≤9 ∧ a.2.2.1≤9) _ R
  rcases L with ⟨I,J⟩|⟨I,J⟩
  · exact barRule K0 P (relaxRow W I J S Q O) rfl rfl rfl
  have K1:barred (local6 z C p h u) t s m:=by
    obtain ⟨a,b,c,F⟩:=K0
    exact ⟨a,b,c,fun _ l _ i _ j=>(F _ l _ i _ j).symm⟩
  exact barRule K1 P (relaxRow W J I Q S O) rfl rfl rfl

theorem Ordinary.mass6 {s t m:ℕ} (H:Ordinary z B C p x y)
    (E:kind6 (design6 z p x y) h u 666 s t m) :
    bulk z h (augment p 2 u) 3=27:=by
  have T:=H.sizes h u
  rw [E.1] at T
  exact T

#print axioms limit6

end Torus.Pencil.Fuse.Arbor
