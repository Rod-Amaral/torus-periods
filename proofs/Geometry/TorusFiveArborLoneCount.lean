import TorusFiveArborLone
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

theorem Lone.stable (H:Lone z i k p) (L:l≠i) (S:Site 3 5 B z C)
    (g:3<B) (I:∀l:K,l≠i → ∀d<3,∀r:K,r≠0 → C (put l 0) d r=81):
    Prefix 3 4 3 (child z l):=by
  have E:=(H.ordinary L S g I).forced.1
  intro x hx y hy
  exact Int.modEq_iff_dvd.mp ((E x hx).trans (E y hy).symm)

theorem Lone.common (H:Lone z i k p) (S:Site 3 5 B z C)
    (g:3<B) (I:∀l:K,l≠i → ∀d<3,∀r:K,r≠0 → C (put l 0) d r=81)
    (N:(l,j)≠(i,k)) (X:x<27):
    z (put l (put j x))≡z (put l (put j 0)) [ZMOD (3:ℤ)^4]:=by
  by_cases L:l=i
  · subst l
    have V:j≠k:=fun E=>N (by rw [E])
    obtain ⟨t,A,D⟩:∃t:K,t≠j ∧ t≠k:=(by decide:∀i l:K,∃s:K,s≠l ∧ s≠i) k j
    have Y:=H.shade (Group.trio i).2.1.symm
    have J:Trio.color z i j=Trio.color z (i+1) 0:=(Y i j).mpr N
    have T:Trio.color z i t=Trio.color z i j:=((Y i t).mpr (by simp [D])).trans J.symm
    have W:Trio.color z i k≠Trio.color z i j:=fun E=>(Y i k).mp (E.trans J) rfl
    have Z:Active (root 3 (child z i)):=⟨k,j,W⟩
    obtain ⟨_,U,R⟩:=S.source
    have F:Prefix 3 3 2 (child (child z i) j):=
      Below.ternary_branch U le_rfl (R.branch i) Z A T
    have P:=F.mod_put (Lip.sub H.lip i) X (by decide:0<3^3)
    rw [Int.modEq_iff_dvd,dy H.lip,pow_succ' _ 3]
    exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp P)
  exact (H.stable L S g I).mod_put H.lip (put_lt j X) (put_lt j (by decide:0<3^3))

theorem Lone.dvdCross (H:Lone z i k p) (L:l≠i) (S:Site 3 5 B z C)
    (g:3<B) (I:∀l:K,l≠i → ∀d<3,∀r:K,r≠0 → C (put l 0) d r=81) (N:r≠0):
    27 ∣ Torus.Tree.cross 4 3 r z l 0:=by
  apply dvd_sum
  intro a _
  rw [sum_digits 3 3]
  apply dvd_sum
  intro b _
  by_cases E:(a,b)=(i,k)
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj E
    refine ⟨0,?_⟩
    rw [mul_zero]
    apply sum_eq_zero
    intro x hx
    apply ite_eq_right
    rintro ⟨U,M⟩
    have T:=Int.modEq_iff_dvd.mpr (Trio.match_fixed N U M).1
    exact H.rare x (mem_range.mp hx) ((T.symm.trans (H.fixed L (by decide))).of_dvd (by decide))
  let F:=fun x:ℕ=> if a≠l ∧ matchAt 3 3 0 r ((put a (put b x):ℤ)-put l 0)
      (z (put a (put b x))-z (put l 0)) then 1 else 0
  have Eq (x:ℕ) (X:x∈range (3^3)):F x=F 0:=by
    have e:(put a (put b x):ℤ) ≡ put a (put b 0) [ZMOD (3:ℕ)]:=by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_natCast,put_cast]
    have a1:=(H.common S g I E (mem_range.mp X)).sub_right (z (put l 0))
    have a2:=Int.ModEq.mul_left' (c:=(3:ℤ)^3) ((e.sub_right (put l 0)).mul_left r.val)
    have J:matchAt 3 3 0 r ((put a (put b x):ℤ)-put l 0)
        (z (put a (put b x))-z (put l 0)) ↔
        matchAt 3 3 0 r ((put a (put b 0):ℤ)-put l 0) (z (put a (put b 0))-z (put l 0)):=by
      rw [matchAt,matchAt,mul_assoc,mul_assoc]
      exact ⟨fun h=>a1.symm.trans (h.trans a2), fun h=>a1.trans (h.trans a2.symm)⟩
    simp only [F,J]
  change 27∣∑x∈range (3^3),F x
  rw [sum_congr rfl Eq,sum_const,card_range,smul_eq_mul]
  exact dvd_mul_right _ _

theorem Lone.impossible (H:Lone z i k p) (L:l≠i) (S:Site 3 5 B z C)
    (g:3<B) (I:∀l:K,l≠i → ∀d<3,∀r:K,r≠0 → C (put l 0) d r=81) (W:∀r:K,r≠0 → C (put l 0) 3 r≤27 ∨ 75≤C (put l 0) 3 r):False:=by
  have E (r:K) (N:r≠0):outer6 (next4 z C l 0 3 r):=by
    obtain ⟨a,A⟩:=H.dvdCross L S g I N
    have X:=W r N
    have Y:C (put l 0) 3 r≤81:=
      (S.state.valid (put_lt l (by decide:0<3^4)) (approved g.le (.inl N))).2
    rw [next4,Torus.Pencil.Arbor.next,A]
    unfold outer6
    omega
  exact (H.ordinary L S g I).forced.2 ⟨E 1 (by decide),E 2 (by decide)⟩

theorem no243 (H:Feasible 3 5 11 z):False:=by
  obtain ⟨i,k,p,A,D⟩:=exception243 H
  have L:Lone z i k p:=⟨H.lip,(onePlace (by decide:5≤5) H).1,A,D⟩
  exact L.impossible (Group.trio i).2.1.symm (initialSite (a:=3) (by decide:2<3) H)
    (by decide) (by intro l _ d _ r _;rfl) (by intro r _;right;change 75≤3^(5-1);decide)

/-- Exact least period at width 243 for positive heights. -/
theorem width243 :
    IsLeast {M | SetPeriod 243 M} 531441 ∧ ∀ M, SetPeriod 243 M → 531441 ∣ M:=
  width243_of_two (fun _ H _=>no243 H) (fun _ H _=>no243 H)

#print axioms Lone.dvdCross
#print axioms Lone.impossible
#print axioms no243
#print axioms width243

end Torus.Pencil.Fuse.Arbor
