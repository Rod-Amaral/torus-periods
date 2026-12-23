import TorusFiveArborThreeRows
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Trio
variable {A n:ℕ} {s:K}

def EightCells (A:ℕ) (z:ℕ→ℤ):Prop:=
  ∃i j:K,∃v:ℤ,∀l t:K,(l,t)≠(i,j) → ∀x<3^A,
    z (put l (put t x))≡v [ZMOD (3:ℤ)^2]

def RowPair (A:ℕ) (z:ℕ→ℤ) (i:K) (v:ℤ):Prop:=
  ∃j k:K,k≠j ∧ ∀t:K,t=j ∨ t=k → ∀x<3^A,
    z (put i (put t x))≡v [ZMOD (3:ℤ)^4]

def FourCells (A:ℕ) (z:ℕ→ℤ):Prop:=
  ∃i l:K,l≠i ∧ ∃v w:ℤ,v≡w [ZMOD (3:ℤ)^3] ∧ RowPair A z i v ∧ RowPair A z l w

def Varies (z:ℕ→ℤ) (i:K):Prop:=Active (root 3 (child z i))

theorem isolatedRow (ha:0<A) (H:Feasible 3 (A+2) (n+1) z)
    (fit:n≤heightIndex 3 (A+1)+1) (flat:¬Active (root 3 z))
    (alone:∀l:K,l≠i → ¬Varies z l):EightCells A z:=by
  obtain ⟨t,u,ut,e⟩:=(H.restrict i).duplicate (by decide)
  obtain ⟨j,_,_,w⟩:=Trio.unused ut
  let c:=color z i t
  refine ⟨i,j,(root 3 z 0).val+3*(c.val:ℤ),?_⟩
  intro l b ne x _
  have g:color z l b=c:=by
    by_cases li:l=i
    · subst l
      rcases w b (fun g=>ne (by rw [g])) with rfl|rfl
      · rfl
      exact e
    exact (fixedColor ha H fit flat (alone l li) (Ne.symm li) ut e b).symm
  have E:root 3 z l=root 3 z 0:=Classical.byContradiction fun g=>flat ⟨l,0,g⟩
  have f:child z l (put b x)≡c.val [ZMOD (3:ℕ)]:=by
    rw [←ZMod.intCast_eq_intCast_iff,residue (Lip.sub H.lip l),Int.cast_natCast,
      ZMod.natCast_zmod_val]
    exact g
  rw [digit_div H.lip l,E,sq]
  exact ((Int.ModEq.mul_left' (c:=(3:ℤ)) f).add_left _)

theorem onePair (ha:0<A) (H:Feasible 3 (A+3) (heightIndex 3 (A+1)+4) z)
    (flat:¬Active (root 3 z)) (V:Varies z i) (li:l≠i) (W:Varies z l)
    (kj:k≠j) (E:color z i j=color z i k):
    RowPair (A+1) z i (z (put i (put j 0))):=by
  refine ⟨j,k,kj,?_⟩
  rintro t (rfl|rfl) x hx
  · exact entryMod H flat V li W _ hx
  exact equalCells rfl ha H rfl flat V li W kj.symm E.symm hx (Nat.pow_pos (by decide))

theorem twoPairs (ha:0<A) (H:Feasible 3 (A+3) (heightIndex 3 (A+1)+4) z)
    (flat:¬Active (root 3 z)) (V:Varies z i) (li:l≠i) (W:Varies z l)
    (kj:k≠j) (E:color z i k=color z i j) (ut:u≠t) (F:color z l u=color z l t)
    (G:color z i j=color z l t):FourCells (A+1) z:=by
  have K0:=put_lt t (Nat.pow_pos (by decide:0<3) (n:=A+1))
  exact ⟨i,l,li,_,_,entryShare ha H flat V li W li K0 (entryTwo H.lip flat G),
    onePair ha H flat V li W kj E.symm,onePair ha H flat W li.symm V ut F.symm⟩

#print axioms isolatedRow
#print axioms twoPairs

end Torus.Pencil.Fuse.Arbor
