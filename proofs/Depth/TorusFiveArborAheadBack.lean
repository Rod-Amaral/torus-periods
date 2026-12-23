import TorusFiveArborAheadLook
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

variable [Fact q.Prime] (ha:0<a) (h:Multi (q^a) n p d f)
    (w:AnchorCore (q^a) p d f S V)
    {x:ZMod (q^a)} (full:scene p f x⊆S) (wide:Enough (q^a) a p d)
    {i:I} (ext:projection p f i∉S)
include ha h w full wide ext

theorem AnchorCore.restore (same:Fixed f V (q^b:ℕ)) {j:I} (J:j∈V):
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

theorem AnchorCore.reset (b:ℕ) : Fixed f V (q^b:ℕ):=by
  induction b with
  | zero=>simp [Int.ModEq,Fixed]
  | succ b ih=>
    intro j J u D
    exact next_fixed (q:=q) (b:=b) (f:=f) (ih j J u D)
      ((w.restore ha h full wide ext ih J).trans (w.restore ha h full wide ext ih D).symm)
end Torus.Near
