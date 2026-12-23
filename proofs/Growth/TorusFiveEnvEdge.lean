import TorusFiveEnvCost
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

open Torus.Tree
variable {p q:ℤ} {z:ℕ→ℤ} {h l m u t:K} {x y:ℕ}

theorem flip (z:ℕ→ℤ) (x y d:ℕ) (r:K):power z x y d r=power z y x d r:=by
  unfold power wt
  apply sum_congr rfl
  intro l _
  have E:Exact 3 l ((x:ℤ)-y)↔Exact 3 l ((y:ℤ)-x):=by
    simp only [Exact,←neg_sub (y:ℤ) x,dvd_neg]
  have F:matchAt 3 d l r ((x:ℤ)-y) (z x-z y) ↔ matchAt 3 d l r ((y:ℤ)-x) (z y-z x):=by
    unfold matchAt
    rw [←neg_sub (y:ℤ) x,←neg_sub (z y) (z x),mul_neg]
    exact ⟨fun h=>by simpa only [neg_neg] using h.neg,fun h=>h.neg⟩
  simp only [E,F]

def edge (z:ℕ→ℤ) (h i j k l:K) (d:ℕ) (r:K):Prop:=
  27≤power z (addr h i j k) (addr h i j l) d r

theorem flip_edge {d:ℕ} (H:edge z h i j k l d r):edge z h i j l k d r:=by
  unfold edge at *
  rwa [flip]

theorem apart (h i j:K) (n:k≠l) : addr h i j k≠addr h i j l:=by
  intro g
  have:=inj h i (a₁:=(j,k)) (a₂:=(j,l)) g
  exact n (congrArg Prod.snd this)

theorem one_edge {d:ℕ} (cap:FitsSlots 3 4 4 z) (n:l≠m)
    (H:edge z h i j k l d r) (Q:edge z h i j k m d w) (g:d=4 ∨ (d=3 ∧ r≠0)):
    r≠w:=by
  rintro rfl
  have:=exclude cap (lt h i j k) (lt h i j l) H (by omega) (by tauto)
    (lt h i j m) (apart h i j n.symm)
  unfold edge at Q
  omega

theorem last_edge (H:k∈lastSet z h i p j u) (Q:l∈lastSet z h i p j u)
    (n:k≠l) : ∃r,edge z h i j k l 4 r:=by
  obtain ⟨s,e⟩:=member H
  obtain ⟨t,f⟩:=member Q
  refine unique_dir (h:=3) (z:=z) (x:=addr h i j k) (y:=addr h i j l) (d:=4)
    (X:=(l.val:ℤ)-k.val) (Y:=t-s) (by decide) ?_ ?_ ?_
  · simp only [addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  · simpa using sub_ne_zero.mpr n.symm
  · rw [e,f];ring

theorem split_edge (H:k∈lastSet z h i p j u) (Q:l∈lastSet z h i p j v)
    (n:k≠l) (U:u≠v):∃r,r≠0 ∧ edge z h i j k l 3 r:=by
  obtain ⟨s,e⟩:=member H
  obtain ⟨t,f⟩:=member Q
  let r:K:=(v-u)/(l-k)
  have L:=sub_ne_zero.mpr n.symm
  refine ⟨r,div_ne_zero (sub_ne_zero.mpr U.symm) L,?_⟩
  unfold edge
  refine earns (h:=3) (X:=(l.val:ℤ)-k.val) (Y:=(v.val:ℤ)-u.val+3*(t-s))
    (by decide) ?_ ?_ ?_ ?_
  · simp only [addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  · simpa using L
  · rw [e,f];ring
  · simp [show (3:K)=0 by decide,r,div_mul_cancel₀ _ L]

theorem unequal (H:k∈lastSet z h i p j u) (Q:l∈lastSet z h i p j v)
    (U:u≠v):k≠l:=by
  rintro rfl
  obtain ⟨s,e⟩:=member H
  obtain ⟨t,f⟩:=member Q
  have X:(u.val:ℤ) ≡ v.val [ZMOD 3]:=by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨s-t,by omega⟩
  rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff] at X
  apply U;simpa using X

#print axioms last_edge
#print axioms split_edge

end Torus.Pencil.Fuse.Envelope
