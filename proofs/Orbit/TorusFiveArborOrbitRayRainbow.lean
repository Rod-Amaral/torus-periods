import TorusFiveArborOrbitRayMix

/- Extend TorusFiveArborRatioColor and RatioBound using maximal conics. -/
namespace Torus.Near
open Finset ArcGap Tall Ovals
open scoped Classical
variable {m n p q a b k t u v d N r s : ℕ} {I J : Type}

theorem Multi.cover_rainbow [NeZero m] [Fact p.Prime] {f:Fin N→Point} (h:Multi m n p d f)
    (hn:0<n) (wide:Space m p d) (large:7≤p) (few:ArcRoom m p d) :
    ∃w:Fin N→Fin (p+1), (∀i j,w i=w j→base m f i=base m f j→i=j) ∧ Rainbow m n f w := by
  obtain ⟨S,A,B⟩:=h.cover_enclose hn large few wide
  have E (i:Fin N):projection p f i∈S:=
    B (base m f i) (mem_image.mpr ⟨i,mem_part.mpr ⟨mem_univ _,rfl⟩,rfl⟩)
  let g (i:Fin N):↥S:=⟨projection p f i,E i⟩
  obtain ⟨e⟩:Nonempty (↥S ↪ Fin (p+1)):=by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_fin]
    exact A.hi
  refine ⟨fun i=>e (g i),?_,?_⟩
  · intro i j G C
    have H:Set.InjOn (projection p f) (stripe f (base m f j):Set (Fin N)):=
      card_image_iff.mp (h.rows (base m f j)).2.1
    exact H (mem_part.mpr ⟨mem_univ _,C⟩) (mem_part.mpr ⟨mem_univ _,rfl⟩)
      (congrArg Subtype.val (e.injective G))
  intro i j k ij ik jk L
  have bad : det (g i).val (g j).val (g k).val ≠ 0 := by
    intro he
    apply h.cap _ _ _ ij ik jk
    exact (Torus.split h.co _ _ _).mpr ⟨L,(plane_det (Tree.prime p) _ _ _).mpr he⟩
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> apply bad <;> rw [e.injective eq] <;> simp [det]
  ring

theorem cover_color [NeZero m] (hp:p.Prime) (hn:0<n) (wide:Space m p d)
    (co:Nat.Coprime (m*n) (p*p)) (large:7≤p) (few:ArcRoom m p d) (enough:d+3≤p+1)
    (big:m*(p+1)≤tau (m*p) (n*p)+d) :
    Paint m n (p+1) (tau (m*p) (n*p)) := by
  let _ : Fact p.Prime:=⟨hp⟩
  obtain ⟨f,cap⟩ := tau_spec (Nat.mul_pos (NeZero.pos m) hp.pos) (Nat.mul_pos hn hp.pos)
  have h : Multi m n p d f := ⟨co,by omega,cap,by rw [Fintype.card_fin];exact big,enough⟩
  obtain ⟨w,_,W⟩:=h.cover_rainbow hn wide large few
  exact ⟨f,w,W⟩
theorem cover_uniform_iff (hp:p.Prime) (hm:0<m) (hn:0<n) (wide:Space m p d)
    (co:Nat.Coprime (m*n) (p*p)) (large:7≤p) (few:ArcRoom m p d) (enough:d+3≤p+1) :
    m*(p+1)≤tau (m*p) (n*p)+d ↔ UniformBound m n (p+1) d:=by
  let _ : NeZero m:=⟨hm.ne'⟩
  constructor
  · intro H
    exact (cover_color hp hn wide co large few enough H).bound hm H
  intro H
  have E:=plane p hp (by omega)
  have F:=H p p hp.pos hp.pos co E.le
  rwa [E,debt,Nat.sub_self,Nat.sub_zero] at F

theorem cover_point_iff (hp:p.Prime) (hm:0<m) (hn:0<n) (wide:Space m p d)
    (co:Nat.Coprime (m*n) (p*p)) (large:7≤p) (few:ArcRoom m p d) (enough:d+3≤p+1) :
    m*(p+1)≤tau (m*p) (n*p)+d ↔ ∃N,Paint m n (p+1) N ∧ m*(p+1)≤N+d:=by
  let _ : NeZero m:=⟨hm.ne'⟩
  refine ⟨fun H=>⟨_,cover_color hp hn wide co large few enough H,H⟩,?_⟩
  rintro ⟨N,U,E⟩
  exact (cover_uniform_iff hp hm hn wide co large few enough).mpr (U.bound hm E)
end Torus.Near
