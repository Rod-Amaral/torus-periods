import TorusFiveArborOrbitRaySkyColor
namespace Torus.Duplex.Sky
open Fill Finset Dusk
open scoped Classical
noncomputable section
variable {q k d n h:ℕ} [Fact q.Prime]
local notation "F" => ZMod q
variable {u v w:ZMod q}

variable {T:Tile q k d} (U:Team T)

theorem Team.triple (I:u∈T.H) (D:v≠w)
    (L:(w-v)*(T.tip u-v^2)=(w^2-v^2)*(u-v)):
    ¬Sync (U.line v) (U.line w) (tag k (T.band u)):=by
  obtain ⟨E,N⟩:=T.chord _ I v w D L
  by_cases X:v∈U.M
  · exact (U.matched X E _).1
  by_cases Y:w∈U.M
  · exact fun H=>(U.matched Y (T.G.sym E) _).1 H.symm
  by_cases V:v∈T.J <;> by_cases W:w∈T.J
  · rw [U.sign V,U.sign W]
    exact tag_same _ _ _ _ (N V W).1 (N V W).2
  · exact U.mixed V Y W _
  · exact fun H=>U.mixed W X V _ H.symm
  exact U.two X Y V W E _

theorem Team.cross (I:u∈T.H) (V:v∈T.H) (D:u≠v)
    (L:(v-u)*(w^2-T.tip u)=(T.tip v-T.tip u)*(w-u)):
    ¬Sync (tag k (T.band u)) (tag k (T.band v)) (U.line w):=by
  obtain ⟨W,N,E⟩:=T.seam _ I _ V D _ L
  rw [U.sign W]
  exact tag_same _ _ _ _ N E

def Team.plan (U:Team T):Plan q (k+(d+1)) where
  odd:=T.odd
  pos:=by omega
  H:=T.H
  M:=U.M
  sep:=U.free.separate
  tip:=T.tip
  bar:=edge k d
  tag:=fun u=>tag k (T.band u)
  shell:=fun _ _=>tag_shell _ _
  line:=U.line
  nz:=edge_ne _ _
  diff:=by
    intro u _ v V E
    apply spare_far (U.extra V)
    rw [E]
    exact tag_first _ _
  one:=fun _ I=>U.fixed (fence_mem.mpr (.inl I))
  spare:=fun _ I=>spare_bar (U.extra I)
  uniq:=fun _ I _=>U.special I
  seam:=fun _ I _ V D _=>U.cross I V D
  avoid:=by
    intro u I v V D w W E
    exact disjoint_left.mp U.mark (T.seam _ I _ V D _ E).1 (home _ W)
  cap:=T.cap
  chord:=fun _ I _ _=>U.triple I
  mid:=by
    intro u I v V w D L
    have E:=(T.chord _ I v w D L).1
    exact ⟨(U.neighbor V E).1,(U.matched V E _).2⟩

theorem Team.count :
    U.plan.scheme.hot.card=T.H.card+(spares k d).card:=by
  rw [Plan.count]
  change T.H.card+U.M.card=_
  exact congrArg (T.H.card+·) (by simpa using Fintype.card_congr U.place)

end
end Torus.Duplex.Sky
