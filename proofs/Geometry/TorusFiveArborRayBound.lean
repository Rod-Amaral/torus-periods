import TorusFiveArborRayCount
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

variable [Fintype κ]
noncomputable def copies (p a d:ℕ) (B:Point) (q:κ→Point):Finset κ:=
  univ.filter (fun v=>Copy p a d B (q v))

omit [Fact p.Prime] in
theorem copy_mem (M:v∈copies p a d B q):Copy p a d B (q v):=(mem_filter.mp M).2

omit [Fact p.Prime] in
theorem twoPlaces (Q:Line r s A B C):
    Line r s A B B ∧ Line r s A C C ∧ Line r s A C B:=by
  obtain ⟨x,y,u,v,X,Y,U,V⟩:=Q
  exact ⟨⟨x,x,u,v,X,Y,X,Y⟩,⟨y,y,u,v,U,V,U,V⟩,⟨y,x,u,v,U,V,X,Y⟩⟩

theorem bound (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I:Constant r s f) (G:Gap p a d (f i u) (f j v))
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Z:Line r s (f i u) (f j v) (f l w))
    (P:Partner p a d (f i u) (f j v) (f l w)):
    (copies p a d (f j v) (f j)).card+(copies p a d (f l w) (f l)).card≤p^k:=by
  let L:=copies p a d (f j v) (f j)
  let R:=copies p a d (f l w) (f l)
  let W:Finset (ι×κ):=L.image (Prod.mk j) ∪ R.image (Prod.mk l)
  have size:W.card=L.card+R.card:=by
    have D:Disjoint (L.image (Prod.mk j)) (R.image (Prod.mk l)):=by
      rw [disjoint_left]
      intro x X Y
      obtain ⟨a,_,rfl⟩:=mem_image.mp X
      obtain ⟨b,_,E⟩:=mem_image.mp Y
      exact jl (congrArg Prod.fst E.symm)
    exact (card_union_of_disjoint D).trans
      (congrArg₂ Nat.add (card_image_of_injective L (fun _ _ T=>congrArg Prod.snd T))
        (card_image_of_injective R (fun _ _ T=>congrArg Prod.snd T)))
  have src (x:ι×κ) (X:x∈W):(∃t∈L,x=(j,t)) ∨ (∃t∈R,x=(l,t)):=by
    rcases mem_union.mp X with Q|Q
    · obtain ⟨t,A,B⟩:=mem_image.mp Q
      exact .inl ⟨t,A,B.symm⟩
    obtain ⟨t,A,B⟩:=mem_image.mp Q
    exact .inr ⟨t,A,B.symm⟩
  apply size.ge.trans
  apply capacity (i:=(i,u)) co H G
  · intro x X
    rcases src x X with ⟨_,_,rfl⟩|⟨_,_,rfl⟩
    · exact fun E=>ij (congrArg Prod.fst E)
    exact fun E=>il (congrArg Prod.fst E)
  · intro x X y Y _
    have move {t b:ι} {x₀ y₀:κ} (Q:Line r s (f i u) (f t x₀) (f b y₀)) (x y:κ):
        Line r s (f i u) (f t x) (f b y):=
      line_congr (Int.ModEq.refl _) (Int.ModEq.refl _) (I t x₀ x).1 (I t x₀ x).2
        (I b y₀ y).1 (I b y₀ y).2 Q
    rcases src x X with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;>rcases src y Y with ⟨_,_,rfl⟩|⟨_,_,rfl⟩
    · exact move (twoPlaces Z).1 _ _
    · exact move Z _ _
    · exact move (twoPlaces Z).2.2 _ _
    exact move (twoPlaces Z).2.1 _ _
  intro x X
  rcases src x X with ⟨t,K,rfl⟩|⟨t,K,rfl⟩
  · exact (here _ _ p a d).replace G (copy_mem (q:=f j) (v:=t) K)
  exact P.replace G (copy_mem (q:=f l) (v:=t) K)

#print axioms bound

end Rays

end Majority

end Pivot

end Torus.Compression
