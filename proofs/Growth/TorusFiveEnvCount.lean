import TorusFiveEnvBranch
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

open Torus.Tree
variable {p q:ℤ} {z:ℕ→ℤ} {h l m u t:K} {x y:ℕ}

def tally (z:ℕ→ℤ) (h i:K) (p:ℤ) (j:K):ℕ:=
   #{k:K|z (addr h i j k) ≡ p [ZMOD 729]}

theorem count (z:ℕ→ℤ) (h i:K) (p:ℤ) (j:K) :
    tally z h i p j=matrix z h i p j 0+matrix z h i p j 1+matrix z h i p j 2:=by
  unfold tally matrix
  rw [←card_union_of_disjoint (separate _ _ _ _ _ (by decide)),
    ←card_union_of_disjoint (disjoint_union_left.mpr
      ⟨separate _ _ _ _ _ (by decide),separate _ _ _ _ _ (by decide)⟩)]
  congr 1
  ext k
  constructor
  · intro H
    obtain ⟨s,e⟩:=Int.modEq_iff_dvd.mp (mem_filter.mp H).2.symm
    let u:K:=(s:K)
    have E:(s:ℤ) ≡ u.val [ZMOD 3]:=by
      rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff]
      simp [u]
    obtain ⟨d,D⟩:=Int.modEq_iff_dvd.mp E
    have H':k∈lastSet z h i p j u:=mem_filter.mpr ⟨mem_univ _,Int.modEq_iff_dvd.mpr ⟨d,by omega⟩⟩
    rw [mem_union,mem_union]
    rcases digits u with h0|h1|h2
    · exact Or.inl (Or.inl (h0 ▸ H'))
    · exact Or.inl (Or.inr (h1 ▸ H'))
    · exact Or.inr (h2 ▸ H')
  · intro t
    rw [mem_union,mem_union] at t
    rcases t with (t|t)|t <;> exact mem_filter.mpr ⟨mem_univ _,low t⟩

def qty (a:Letter) := if a.val≤2 then a.val else if a.val=3 then 2 else 3

theorem form_size : ∀a:Letter,∀u:K,
    form a (0-u)+form a (1-u)+form a (2-u)=qty a:=by decide +kernel

theorem how_many (H:Profile (matrix z h i p) j a):tally z h i p j=qty a:=by
  obtain ⟨u,F⟩:=H
  rw [count,F,F,F,form_size]

#print axioms how_many

end Torus.Pencil.Fuse.Envelope
