import TorusFiveArborOrbitRayTilt

/- Adapted from TorusFiveArborAheadLook, TorusFiveArborAheadBack, TorusFiveArborAheadPower for arbitrary maximal conics. -/
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [Fact q.Prime] (ha:0<a) (h:Multi (q^a) n p d f)
    (w:CoverCore (q^a) p d f S V)
    {x:ZMod (q^a)} (full:scene p f x⊆S) (wide:Enough (q^a) a p d)
    {i:I} (ext:projection p f i∉S)
include ha h w full wide ext

theorem CoverCore.look (same:Fixed f V (q^b:ℕ)) (k:ℕ) (u:k≤a) :
    ∃ U:Finset I, CoverDense (q^a) p (budget (q^a) d k) f S U ∧ Fixed f U (q^(b+k):ℕ):=by
  induction k with
  | zero=>exact ⟨V,⟨w.anchor,w.out,w.count⟩,same⟩
  | succ k ih=>
    obtain ⟨U,W,B⟩:=ih (by omega)
    exact W.advance ha h full ext B (wide k u)

theorem CoverCore.aligned (same:Fixed f V (q^b:ℕ)) {j:I} (e:projection p f j∉S) :
    step (q^a) f (q^b:ℕ) i=step (q^a) f (q^b:ℕ) j:=by
  obtain ⟨U,W,B⟩:=w.look ha h full wide ext same a le_rfl
  exact div_digits (f:=f) (b:=b) (a:=a) (Tree.prime q) (same i (w.out _ ext) j (w.out _ e))
    (B i (W.out _ ext) j (W.out _ e))
end Torus.Near

namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [Fact q.Prime] (ha:0<a) (h:Multi (q^a) n p d f)
    (w:CoverCore (q^a) p d f S V)
    {x:ZMod (q^a)} (full:scene p f x⊆S) (wide:Enough (q^a) a p d)
    {i:I} (ext:projection p f i∉S)
include ha h w full wide ext

theorem CoverCore.restore (same:Fixed f V (q^b:ℕ)) {j:I} (J:j∈V):
    step q f (q^b:ℕ) j=step q f (q^b:ℕ) i:=by
  let z:ℤ:=↑(q^b:ℕ)
  have simple {u:I} (e:projection p f u∉S):step q f z u=step q f z i:=by
    obtain ⟨U,W,B⟩:=w.look ha h full wide ext same 0 (Nat.zero_le _)
    exact W.outside ha h B full (wide 0 ha) e ext
  by_cases E:projection p f j∈S
  case neg=>exact simple E
  obtain ⟨u,v,N,R,B,C,G⟩:=w.link j J E
  apply Eq.trans _ (simple B)
  by_contra D
  obtain ⟨c,K⟩:=unit_reach ha J D
  have E':step (q^a) f z u=step (q^a) f z v:=w.aligned ha h full wide B same C
  have T:u∈beam V f z u c:=mem_part.mpr ⟨w.out _ B,rfl⟩
  have Y:v∈beam V f z u c:=by
    refine mem_part.mpr ⟨w.out _ C,?_⟩
    rw [R,E']
  apply h.cap u v j N (fun e => B (e.symm ▸ E)) (fun e => C (e.symm ▸ E))
  apply (Torus.split h.co _ _ _).mpr
  exact ⟨tilt f V z same c _ u T v Y j K,(plane_det (Tree.prime p) _ _ _).mpr G⟩

theorem CoverCore.reset (b:ℕ) : Fixed f V (q^b:ℕ):=by
  induction b with
  | zero=>simp [Int.ModEq,Fixed]
  | succ b ih=>
    intro j J u D
    exact next_fixed (q:=q) (b:=b) (f:=f) (ih j J u D)
      ((w.restore ha h full wide ext ih J).trans (w.restore ha h full wide ext ih D).symm)
end Torus.Near

namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

theorem Multi.cover_support_power [Fact q.Prime] (ha:0<a) (h:Multi (q^a) (q^k) p d f)
    (wide:Enough (q^a) a p d) {x:Q} (A:OrbitRay.Closed S) (B:scene p f x⊆S) (c:Q):
    scene p f c⊆S:=by
  by_contra no
  obtain ⟨V,w⟩ := h.cover_find_anchor A no
  obtain ⟨y,hy,ext⟩ := not_subset.mp no
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have same := w.reset ha h (x:=x) B wide ext k
  have upper : V.card≤p+1 := by
    refine (h.section V ?_).1
    intro i hi l hl u hu
    exact ⟨(f l).1-(f i).1,(f u).1-(f i).1,1,0,by simp,
      by simpa using (same l hl i hi).sub_right (f i).2,
      by simp,by simpa using (same u hu i hi).sub_right (f i).2⟩
  have L:=w.count
  have K:=wide 0 ha
  rw [budget] at K
  have Y:2≤q^a:=(Tree.prime q).two_le.trans (Nat.le_self_pow ha.ne' _)
  have :=Nat.mul_le_mul_right (p+1) Y
  omega
end Torus.Near
