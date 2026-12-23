import TorusFiveArborUnitSix
import TorusFiveArborMarkedSolid
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

variable {f:ℕ→K} {e:K}

theorem Unit6.bigCross (H:Unit6 z B C f e i) (x:ℕ) (r:K):
    243∣Torus.Tree.cross 5 3 r z i x:=by
  apply dvd_sum
  intro l _
  by_cases N:l=i
  · simp [N]
  let F:=fun y:ℕ=> if l≠i ∧ matchAt 3 3 0 r ((put l y:ℤ)-put i x)
      (z (put l y)-z (put i x)) then 1 else 0
  have E (y:ℕ) (Y:y∈range (3^5)):F y=F 0:=by
    have e:(put l y:ℤ) ≡ put l 0 [ZMOD (3:ℕ)]:=by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_natCast,put_cast]
    have a1:=((H.outside N).mod_put H.site.ok.lip (mem_range.mp Y) (by decide:0<3^5)).sub_right (z (put i x))
    have a2:=Int.ModEq.mul_left' (c:=(3:ℤ)^3) ((e.sub_right (put i x)).mul_left r.val)
    have J:matchAt 3 3 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)) ↔
        matchAt 3 3 0 r ((put l 0:ℤ)-put i x) (z (put l 0)-z (put i x)):=by
      rw [matchAt,matchAt,mul_assoc,mul_assoc]
      exact ⟨fun h=>a1.symm.trans (h.trans a2), fun h=>a1.trans (h.trans a2.symm)⟩
    simp only [F,J]
  change 243∣∑y∈range (3^5),F y
  rw [sum_congr rfl E,sum_const,card_range,smul_eq_mul]
  exact dvd_mul_right _ _

theorem Unit6.solid (H:Unit6 z B C f e i):Solid 3 6 f e:=by
  have S:=H.site
  have I:Intact 3 6 2 C:=fun _ hx _ hd _ hn=>H.funds _ hx _ (by omega) _ hn
  have A:Solid 3 5 (f ∘ put i) e:=by
    refine markedSolid (S.step H.pre.flat i) H.high (H.pre.down S.ok.lip i)
      (H.left.move S.ok.lip H.pre i) (H.tint.down S.ok.lip i) ?_ H.few ?_
    · intro x hx X d D r N
      by_cases W:d<2
      · exact I.step H.pre i x hx d W r N
      have E:=H.sum (l:=i) hx X
      rw [ite_eq_left rfl] at E
      have G:Torus.Tree.cross 5 2 r z i x=0:=by
        rcases (digits r).resolve_left N with rfl|rfl <;> omega
      rw [show d=2 by omega,Torus.Pencil.Arbor.next,H.funds _ (put_lt (a:=5) i hx) 2 (by decide) r N,G]
      decide
    intro x hx X r N
    have W:=H.space _ (put_lt (a:=5) i hx) X r N
    have U:C (put i x) 3 r≤243:=(S.state.valid (put_lt (a:=5) i hx) (approved H.high.le (.inl N))).2
    obtain ⟨a,E⟩:=H.bigCross x r
    rw [Torus.Pencil.Arbor.next,E]
    unfold gap6
    omega
  intro x hx
  obtain ⟨l,y,Y,rfl⟩:=Torus.Pencil.breakdown hx
  by_cases N:l=i
  · subst l;exact A y Y
  exact H.rest l N y Y

#print axioms Unit6.solid

end Torus.Pencil.Fuse.Arbor
