import UnitaryElevenSimpleStandalone
open UnitaryComponentSearch
namespace ElevenSurvivors

set_option maxRecDepth 64000
set_option maxHeartbeats 0

def twentyThree : State := ((((((initial.next 3).next 7).next 13).next 19).next 23).next 25)
def twentyNine : State := ((((((initial.next 3).next 7).next 13).next 19).next 25).next 29)

theorem residual_twenty_three : ¬Feasible 4 twentyThree :=
  Eleven.closeWithSeed_sound 4 twentyThree (by decide +kernel)
theorem residual_twenty_nine : ¬Feasible 4 twentyNine :=
  Eleven.closeWithSeed_sound 4 twentyNine (by decide +kernel)

end ElevenSurvivors
#print axioms ElevenSurvivors.residual_twenty_three
#print axioms ElevenSurvivors.residual_twenty_nine
