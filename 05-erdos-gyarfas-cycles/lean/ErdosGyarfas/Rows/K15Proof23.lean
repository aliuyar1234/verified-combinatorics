import ErdosGyarfas.Rows.K15Data23
import ErdosGyarfas.Rows.K15Proof22

namespace ErdosGyarfas.Rows.K15
open RowForcing PatternTree
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem f4901 : RowForcing.Closed 15 s4901 :=
  checked [⟨s4900,f4900⟩] seg4901 valid4901

theorem f4902 : RowForcing.Closed 15 s4902 :=
  checked [⟨s4901,f4901⟩] seg4902 valid4902

theorem f4903 : RowForcing.Closed 15 s4903 :=
  checked [⟨s4896,f4896⟩,⟨s4902,f4902⟩] seg4903 valid4903

theorem f4904 : RowForcing.Closed 15 s4904 :=
  checked [⟨s4896,f4896⟩,⟨s4903,f4903⟩] seg4904 valid4904

theorem f4905 : RowForcing.Closed 15 s4905 :=
  checked [] seg4905 valid4905

theorem f4906 : RowForcing.Closed 15 s4906 :=
  checked [] seg4906 valid4906

theorem f4907 : RowForcing.Closed 15 s4907 :=
  checked [⟨s4897,f4897⟩,⟨s3861,f3861⟩,⟨s4905,f4905⟩,⟨s4906,f4906⟩] seg4907 valid4907

theorem f4908 : RowForcing.Closed 15 s4908 :=
  checked [⟨s4897,f4897⟩,⟨s4904,f4904⟩,⟨s4907,f4907⟩] seg4908 valid4908

theorem f4909 : RowForcing.Closed 15 s4909 :=
  checked [⟨s4884,f4884⟩,⟨s4889,f4889⟩,⟨s4896,f4896⟩,⟨s4908,f4908⟩] seg4909 valid4909

theorem f4910 : RowForcing.Closed 15 s4910 :=
  checked [⟨s4884,f4884⟩,⟨s4889,f4889⟩,⟨s4909,f4909⟩] seg4910 valid4910

theorem f4911 : RowForcing.Closed 15 s4911 :=
  checked [⟨s4843,f4843⟩,⟨s4857,f4857⟩,⟨s4910,f4910⟩] seg4911 valid4911

theorem f4912 : RowForcing.Closed 15 s4912 :=
  checked [] seg4912 valid4912

theorem f4913 : RowForcing.Closed 15 s4913 :=
  checked [] seg4913 valid4913

theorem f4914 : RowForcing.Closed 15 s4914 :=
  checked [⟨s4912,f4912⟩,⟨s3923,f3923⟩,⟨s4913,f4913⟩] seg4914 valid4914

theorem f4915 : RowForcing.Closed 15 s4915 :=
  checked [] seg4915 valid4915

theorem f4916 : RowForcing.Closed 15 s4916 :=
  checked [⟨s4915,f4915⟩] seg4916 valid4916

theorem f4917 : RowForcing.Closed 15 s4917 :=
  checked [⟨s4916,f4916⟩] seg4917 valid4917

theorem f4918 : RowForcing.Closed 15 s4918 :=
  checked [⟨s4917,f4917⟩] seg4918 valid4918

theorem f4919 : RowForcing.Closed 15 s4919 :=
  checked [⟨s4707,f4707⟩,⟨s4918,f4918⟩] seg4919 valid4919

theorem f4920 : RowForcing.Closed 15 s4920 :=
  checked [⟨s4919,f4919⟩] seg4920 valid4920

theorem f4921 : RowForcing.Closed 15 s4921 :=
  checked [⟨s3861,f3861⟩] seg4921 valid4921

theorem f4922 : RowForcing.Closed 15 s4922 :=
  checked [] seg4922 valid4922

theorem f4923 : RowForcing.Closed 15 s4923 :=
  checked [⟨s4922,f4922⟩] seg4923 valid4923

theorem f4924 : RowForcing.Closed 15 s4924 :=
  checked [⟨s4923,f4923⟩] seg4924 valid4924

theorem f4925 : RowForcing.Closed 15 s4925 :=
  checked [⟨s4924,f4924⟩] seg4925 valid4925

theorem f4926 : RowForcing.Closed 15 s4926 :=
  checked [⟨s4925,f4925⟩] seg4926 valid4926

theorem f4927 : RowForcing.Closed 15 s4927 :=
  checked [] seg4927 valid4927

theorem f4928 : RowForcing.Closed 15 s4928 :=
  checked [⟨s4921,f4921⟩,⟨s4844,f4844⟩,⟨s4927,f4927⟩] seg4928 valid4928

theorem f4929 : RowForcing.Closed 15 s4929 :=
  checked [⟨s4928,f4928⟩] seg4929 valid4929

theorem f4930 : RowForcing.Closed 15 s4930 :=
  checked [⟨s4929,f4929⟩] seg4930 valid4930

theorem f4931 : RowForcing.Closed 15 s4931 :=
  checked [] seg4931 valid4931

theorem f4932 : RowForcing.Closed 15 s4932 :=
  checked [⟨s4930,f4930⟩,⟨s4931,f4931⟩] seg4932 valid4932

theorem f4933 : RowForcing.Closed 15 s4933 :=
  checked [] seg4933 valid4933

theorem f4934 : RowForcing.Closed 15 s4934 :=
  checked [⟨s4921,f4921⟩,⟨s4844,f4844⟩,⟨s4933,f4933⟩] seg4934 valid4934

theorem f4935 : RowForcing.Closed 15 s4935 :=
  checked [⟨s4930,f4930⟩,⟨s4932,f4932⟩,⟨s4934,f4934⟩] seg4935 valid4935

theorem f4936 : RowForcing.Closed 15 s4936 :=
  checked [⟨s4930,f4930⟩,⟨s4932,f4932⟩,⟨s4935,f4935⟩] seg4936 valid4936

theorem f4937 : RowForcing.Closed 15 s4937 :=
  checked [⟨s4926,f4926⟩,⟨s4936,f4936⟩] seg4937 valid4937

theorem f4938 : RowForcing.Closed 15 s4938 :=
  checked [⟨s4926,f4926⟩,⟨s4937,f4937⟩] seg4938 valid4938

theorem f4939 : RowForcing.Closed 15 s4939 :=
  checked [] seg4939 valid4939

theorem f4940 : RowForcing.Closed 15 s4940 :=
  checked [⟨s4939,f4939⟩] seg4940 valid4940

theorem f4941 : RowForcing.Closed 15 s4941 :=
  checked [] seg4941 valid4941

theorem f4942 : RowForcing.Closed 15 s4942 :=
  checked [⟨s4921,f4921⟩,⟨s4844,f4844⟩,⟨s4941,f4941⟩] seg4942 valid4942

theorem f4943 : RowForcing.Closed 15 s4943 :=
  checked [⟨s4942,f4942⟩] seg4943 valid4943

theorem f4944 : RowForcing.Closed 15 s4944 :=
  checked [⟨s4943,f4943⟩] seg4944 valid4944

theorem f4945 : RowForcing.Closed 15 s4945 :=
  checked [] seg4945 valid4945

theorem f4946 : RowForcing.Closed 15 s4946 :=
  checked [⟨s4945,f4945⟩] seg4946 valid4946

theorem f4947 : RowForcing.Closed 15 s4947 :=
  checked [⟨s4946,f4946⟩] seg4947 valid4947

theorem f4948 : RowForcing.Closed 15 s4948 :=
  checked [⟨s4947,f4947⟩] seg4948 valid4948

theorem f4949 : RowForcing.Closed 15 s4949 :=
  checked [⟨s4948,f4948⟩] seg4949 valid4949

theorem f4950 : RowForcing.Closed 15 s4950 :=
  checked [⟨s4949,f4949⟩] seg4950 valid4950

theorem f4951 : RowForcing.Closed 15 s4951 :=
  checked [] seg4951 valid4951

theorem f4952 : RowForcing.Closed 15 s4952 :=
  checked [⟨s4951,f4951⟩] seg4952 valid4952

theorem f4953 : RowForcing.Closed 15 s4953 :=
  checked [⟨s4952,f4952⟩] seg4953 valid4953

theorem f4954 : RowForcing.Closed 15 s4954 :=
  checked [⟨s4953,f4953⟩] seg4954 valid4954

theorem f4955 : RowForcing.Closed 15 s4955 :=
  checked [] seg4955 valid4955

theorem f4956 : RowForcing.Closed 15 s4956 :=
  checked [⟨s4955,f4955⟩] seg4956 valid4956

theorem f4957 : RowForcing.Closed 15 s4957 :=
  checked [⟨s4956,f4956⟩] seg4957 valid4957

theorem f4958 : RowForcing.Closed 15 s4958 :=
  checked [⟨s4707,f4707⟩,⟨s4957,f4957⟩] seg4958 valid4958

theorem f4959 : RowForcing.Closed 15 s4959 :=
  checked [⟨s4958,f4958⟩] seg4959 valid4959

theorem f4960 : RowForcing.Closed 15 s4960 :=
  checked [⟨s4959,f4959⟩] seg4960 valid4960

theorem f4961 : RowForcing.Closed 15 s4961 :=
  checked [⟨s4960,f4960⟩] seg4961 valid4961

theorem f4962 : RowForcing.Closed 15 s4962 :=
  checked [⟨s4961,f4961⟩] seg4962 valid4962

theorem f4963 : RowForcing.Closed 15 s4963 :=
  checked [] seg4963 valid4963

theorem f4964 : RowForcing.Closed 15 s4964 :=
  checked [] seg4964 valid4964

theorem f4965 : RowForcing.Closed 15 s4965 :=
  checked [⟨s4963,f4963⟩,⟨s4964,f4964⟩,⟨s4962,f4962⟩] seg4965 valid4965

theorem f4966 : RowForcing.Closed 15 s4966 :=
  checked [⟨s4950,f4950⟩,⟨s4954,f4954⟩,⟨s4962,f4962⟩,⟨s4965,f4965⟩] seg4966 valid4966

theorem f4967 : RowForcing.Closed 15 s4967 :=
  checked [⟨s4950,f4950⟩,⟨s4954,f4954⟩,⟨s4966,f4966⟩] seg4967 valid4967

theorem f4968 : RowForcing.Closed 15 s4968 :=
  checked [⟨s4938,f4938⟩,⟨s4921,f4921⟩,⟨s4940,f4940⟩,⟨s4944,f4944⟩,⟨s4967,f4967⟩] seg4968 valid4968

theorem f4969 : RowForcing.Closed 15 s4969 :=
  checked [⟨s4938,f4938⟩,⟨s4921,f4921⟩,⟨s4940,f4940⟩,⟨s4968,f4968⟩] seg4969 valid4969

theorem f4970 : RowForcing.Closed 15 s4970 :=
  checked [⟨s4920,f4920⟩,⟨s4921,f4921⟩,⟨s4969,f4969⟩] seg4970 valid4970

theorem f4971 : RowForcing.Closed 15 s4971 :=
  checked [⟨s4970,f4970⟩] seg4971 valid4971

theorem f4972 : RowForcing.Closed 15 s4972 :=
  checked [] seg4972 valid4972

theorem f4973 : RowForcing.Closed 15 s4973 :=
  checked [] seg4973 valid4973

theorem f4974 : RowForcing.Closed 15 s4974 :=
  checked [⟨s4973,f4973⟩] seg4974 valid4974

theorem f4975 : RowForcing.Closed 15 s4975 :=
  checked [⟨s4974,f4974⟩] seg4975 valid4975

theorem f4976 : RowForcing.Closed 15 s4976 :=
  checked [] seg4976 valid4976

theorem f4977 : RowForcing.Closed 15 s4977 :=
  checked [⟨s4976,f4976⟩] seg4977 valid4977

theorem f4978 : RowForcing.Closed 15 s4978 :=
  checked [⟨s4975,f4975⟩,⟨s4977,f4977⟩] seg4978 valid4978

theorem f4979 : RowForcing.Closed 15 s4979 :=
  checked [⟨s4972,f4972⟩,⟨s4978,f4978⟩] seg4979 valid4979

theorem f4980 : RowForcing.Closed 15 s4980 :=
  checked [⟨s4979,f4979⟩] seg4980 valid4980

theorem f4981 : RowForcing.Closed 15 s4981 :=
  checked [⟨s4980,f4980⟩] seg4981 valid4981

theorem f4982 : RowForcing.Closed 15 s4982 :=
  checked [⟨s4981,f4981⟩] seg4982 valid4982

theorem f4983 : RowForcing.Closed 15 s4983 :=
  checked [] seg4983 valid4983

theorem f4984 : RowForcing.Closed 15 s4984 :=
  checked [⟨s4983,f4983⟩] seg4984 valid4984

theorem f4985 : RowForcing.Closed 15 s4985 :=
  checked [⟨s4984,f4984⟩] seg4985 valid4985

theorem f4986 : RowForcing.Closed 15 s4986 :=
  checked [] seg4986 valid4986

theorem f4987 : RowForcing.Closed 15 s4987 :=
  checked [⟨s4986,f4986⟩] seg4987 valid4987

theorem f4988 : RowForcing.Closed 15 s4988 :=
  checked [⟨s4985,f4985⟩,⟨s4987,f4987⟩] seg4988 valid4988

theorem f4989 : RowForcing.Closed 15 s4989 :=
  checked [] seg4989 valid4989

theorem f4990 : RowForcing.Closed 15 s4990 :=
  checked [] seg4990 valid4990

theorem f4991 : RowForcing.Closed 15 s4991 :=
  checked [⟨s4990,f4990⟩] seg4991 valid4991

theorem f4992 : RowForcing.Closed 15 s4992 :=
  checked [⟨s4991,f4991⟩] seg4992 valid4992

theorem f4993 : RowForcing.Closed 15 s4993 :=
  checked [⟨s4992,f4992⟩] seg4993 valid4993

theorem f4994 : RowForcing.Closed 15 s4994 :=
  checked [] seg4994 valid4994

theorem f4995 : RowForcing.Closed 15 s4995 :=
  checked [⟨s4994,f4994⟩] seg4995 valid4995

theorem f4996 : RowForcing.Closed 15 s4996 :=
  checked [⟨s4995,f4995⟩] seg4996 valid4996

theorem f4997 : RowForcing.Closed 15 s4997 :=
  checked [] seg4997 valid4997

theorem f4998 : RowForcing.Closed 15 s4998 :=
  checked [⟨s4997,f4997⟩] seg4998 valid4998

theorem f4999 : RowForcing.Closed 15 s4999 :=
  checked [⟨s4993,f4993⟩,⟨s4996,f4996⟩,⟨s4998,f4998⟩] seg4999 valid4999

theorem f5000 : RowForcing.Closed 15 s5000 :=
  checked [⟨s4989,f4989⟩,⟨s4999,f4999⟩] seg5000 valid5000

theorem f5001 : RowForcing.Closed 15 s5001 :=
  checked [⟨s4989,f4989⟩,⟨s5000,f5000⟩] seg5001 valid5001

theorem f5002 : RowForcing.Closed 15 s5002 :=
  checked [⟨s1077,f1077⟩] seg5002 valid5002

theorem f5003 : RowForcing.Closed 15 s5003 :=
  checked [] seg5003 valid5003

theorem f5004 : RowForcing.Closed 15 s5004 :=
  checked [] seg5004 valid5004

theorem f5005 : RowForcing.Closed 15 s5005 :=
  checked [⟨s5003,f5003⟩,⟨s3948,f3948⟩,⟨s5004,f5004⟩] seg5005 valid5005

theorem f5006 : RowForcing.Closed 15 s5006 :=
  checked [⟨s5005,f5005⟩] seg5006 valid5006

theorem f5007 : RowForcing.Closed 15 s5007 :=
  checked [⟨s4982,f4982⟩,⟨s4988,f4988⟩,⟨s4989,f4989⟩,⟨s5001,f5001⟩,⟨s2719,f2719⟩,⟨s4843,f4843⟩,⟨s5002,f5002⟩,⟨s5006,f5006⟩] seg5007 valid5007

theorem f5008 : RowForcing.Closed 15 s5008 :=
  checked [⟨s2719,f2719⟩,⟨s4843,f4843⟩,⟨s4844,f4844⟩,⟨s4911,f4911⟩,⟨s4914,f4914⟩,⟨s4971,f4971⟩,⟨s5007,f5007⟩] seg5008 valid5008

theorem f5009 : RowForcing.Closed 15 s5009 :=
  checked [] seg5009 valid5009

theorem f5010 : RowForcing.Closed 15 s5010 :=
  checked [⟨s5009,f5009⟩] seg5010 valid5010

theorem f5011 : RowForcing.Closed 15 s5011 :=
  checked [⟨s5010,f5010⟩] seg5011 valid5011

theorem f5012 : RowForcing.Closed 15 s5012 :=
  checked [] seg5012 valid5012

theorem f5013 : RowForcing.Closed 15 s5013 :=
  checked [⟨s5012,f5012⟩] seg5013 valid5013

theorem f5014 : RowForcing.Closed 15 s5014 :=
  checked [⟨s4513,f4513⟩,⟨s5013,f5013⟩] seg5014 valid5014

theorem f5015 : RowForcing.Closed 15 s5015 :=
  checked [⟨s5011,f5011⟩,⟨s5014,f5014⟩] seg5015 valid5015

theorem f5016 : RowForcing.Closed 15 s5016 :=
  checked [⟨s5015,f5015⟩] seg5016 valid5016

theorem f5017 : RowForcing.Closed 15 s5017 :=
  checked [] seg5017 valid5017

theorem f5018 : RowForcing.Closed 15 s5018 :=
  checked [] seg5018 valid5018

theorem f5019 : RowForcing.Closed 15 s5019 :=
  checked [] seg5019 valid5019

theorem f5020 : RowForcing.Closed 15 s5020 :=
  checked [⟨s5019,f5019⟩] seg5020 valid5020

theorem f5021 : RowForcing.Closed 15 s5021 :=
  checked [] seg5021 valid5021

theorem f5022 : RowForcing.Closed 15 s5022 :=
  checked [⟨s5021,f5021⟩] seg5022 valid5022

theorem f5023 : RowForcing.Closed 15 s5023 :=
  checked [⟨s5022,f5022⟩] seg5023 valid5023

theorem f5024 : RowForcing.Closed 15 s5024 :=
  checked [] seg5024 valid5024

theorem f5025 : RowForcing.Closed 15 s5025 :=
  checked [⟨s5024,f5024⟩] seg5025 valid5025

theorem f5026 : RowForcing.Closed 15 s5026 :=
  checked [⟨s5017,f5017⟩,⟨s5023,f5023⟩,⟨s5018,f5018⟩,⟨s5025,f5025⟩] seg5026 valid5026

theorem f5027 : RowForcing.Closed 15 s5027 :=
  checked [⟨s5020,f5020⟩,⟨s5026,f5026⟩] seg5027 valid5027

theorem f5028 : RowForcing.Closed 15 s5028 :=
  checked [⟨s5017,f5017⟩,⟨s5018,f5018⟩,⟨s5027,f5027⟩] seg5028 valid5028

theorem f5029 : RowForcing.Closed 15 s5029 :=
  checked [⟨s5017,f5017⟩,⟨s5028,f5028⟩] seg5029 valid5029

theorem f5030 : RowForcing.Closed 15 s5030 :=
  checked [] seg5030 valid5030

theorem f5031 : RowForcing.Closed 15 s5031 :=
  checked [⟨s5030,f5030⟩] seg5031 valid5031

theorem f5032 : RowForcing.Closed 15 s5032 :=
  checked [] seg5032 valid5032

theorem f5033 : RowForcing.Closed 15 s5033 :=
  checked [⟨s5032,f5032⟩] seg5033 valid5033

theorem f5034 : RowForcing.Closed 15 s5034 :=
  checked [⟨s5031,f5031⟩,⟨s5033,f5033⟩] seg5034 valid5034

theorem f5035 : RowForcing.Closed 15 s5035 :=
  checked [⟨s5016,f5016⟩,⟨s5029,f5029⟩,⟨s5034,f5034⟩] seg5035 valid5035

theorem f5036 : RowForcing.Closed 15 s5036 :=
  checked [⟨s5035,f5035⟩] seg5036 valid5036

theorem f5037 : RowForcing.Closed 15 s5037 :=
  checked [] seg5037 valid5037

theorem f5038 : RowForcing.Closed 15 s5038 :=
  checked [⟨s5037,f5037⟩] seg5038 valid5038

theorem f5039 : RowForcing.Closed 15 s5039 :=
  checked [] seg5039 valid5039

theorem f5040 : RowForcing.Closed 15 s5040 :=
  checked [⟨s5039,f5039⟩] seg5040 valid5040

theorem f5041 : RowForcing.Closed 15 s5041 :=
  checked [] seg5041 valid5041

theorem f5042 : RowForcing.Closed 15 s5042 :=
  checked [⟨s5041,f5041⟩] seg5042 valid5042

theorem f5043 : RowForcing.Closed 15 s5043 :=
  checked [⟨s5042,f5042⟩] seg5043 valid5043

theorem f5044 : RowForcing.Closed 15 s5044 :=
  checked [] seg5044 valid5044

theorem f5045 : RowForcing.Closed 15 s5045 :=
  checked [] seg5045 valid5045

theorem f5046 : RowForcing.Closed 15 s5046 :=
  checked [] seg5046 valid5046

theorem f5047 : RowForcing.Closed 15 s5047 :=
  checked [⟨s5046,f5046⟩] seg5047 valid5047

theorem f5048 : RowForcing.Closed 15 s5048 :=
  checked [⟨s5038,f5038⟩,⟨s5045,f5045⟩,⟨s5047,f5047⟩] seg5048 valid5048

theorem f5049 : RowForcing.Closed 15 s5049 :=
  checked [⟨s4513,f4513⟩] seg5049 valid5049

theorem f5050 : RowForcing.Closed 15 s5050 :=
  checked [] seg5050 valid5050

theorem f5051 : RowForcing.Closed 15 s5051 :=
  checked [] seg5051 valid5051

theorem f5052 : RowForcing.Closed 15 s5052 :=
  checked [] seg5052 valid5052

theorem f5053 : RowForcing.Closed 15 s5053 :=
  checked [] seg5053 valid5053

theorem f5054 : RowForcing.Closed 15 s5054 :=
  checked [⟨s5052,f5052⟩,⟨s5053,f5053⟩] seg5054 valid5054

theorem f5055 : RowForcing.Closed 15 s5055 :=
  checked [⟨s5050,f5050⟩,⟨s5051,f5051⟩,⟨s5054,f5054⟩] seg5055 valid5055

theorem f5056 : RowForcing.Closed 15 s5056 :=
  checked [⟨s5049,f5049⟩,⟨s5048,f5048⟩,⟨s5055,f5055⟩] seg5056 valid5056

theorem f5057 : RowForcing.Closed 15 s5057 :=
  checked [⟨s5044,f5044⟩,⟨s5043,f5043⟩,⟨s5048,f5048⟩,⟨s5056,f5056⟩] seg5057 valid5057

theorem f5058 : RowForcing.Closed 15 s5058 :=
  checked [⟨s5040,f5040⟩,⟨s5043,f5043⟩,⟨s5057,f5057⟩] seg5058 valid5058

theorem f5059 : RowForcing.Closed 15 s5059 :=
  checked [⟨s5038,f5038⟩,⟨s5058,f5058⟩] seg5059 valid5059

theorem f5060 : RowForcing.Closed 15 s5060 :=
  checked [] seg5060 valid5060

theorem f5061 : RowForcing.Closed 15 s5061 :=
  checked [⟨s862,f862⟩,⟨s5060,f5060⟩] seg5061 valid5061

theorem f5062 : RowForcing.Closed 15 s5062 :=
  checked [⟨s870,f870⟩,⟨s5061,f5061⟩] seg5062 valid5062

theorem f5063 : RowForcing.Closed 15 s5063 :=
  checked [⟨s5062,f5062⟩] seg5063 valid5063

theorem f5064 : RowForcing.Closed 15 s5064 :=
  checked [⟨s5063,f5063⟩] seg5064 valid5064

theorem f5065 : RowForcing.Closed 15 s5065 :=
  checked [⟨s1222,f1222⟩,⟨s5064,f5064⟩] seg5065 valid5065

theorem f5066 : RowForcing.Closed 15 s5066 :=
  checked [] seg5066 valid5066

theorem f5067 : RowForcing.Closed 15 s5067 :=
  checked [⟨s5066,f5066⟩] seg5067 valid5067

theorem f5068 : RowForcing.Closed 15 s5068 :=
  checked [] seg5068 valid5068

theorem f5069 : RowForcing.Closed 15 s5069 :=
  checked [] seg5069 valid5069

theorem f5070 : RowForcing.Closed 15 s5070 :=
  checked [⟨s5069,f5069⟩] seg5070 valid5070

theorem f5071 : RowForcing.Closed 15 s5071 :=
  checked [] seg5071 valid5071

theorem f5072 : RowForcing.Closed 15 s5072 :=
  checked [] seg5072 valid5072

theorem f5073 : RowForcing.Closed 15 s5073 :=
  checked [⟨s5072,f5072⟩] seg5073 valid5073

theorem f5074 : RowForcing.Closed 15 s5074 :=
  checked [⟨s5073,f5073⟩] seg5074 valid5074

theorem f5075 : RowForcing.Closed 15 s5075 :=
  checked [⟨s5074,f5074⟩] seg5075 valid5075

theorem f5076 : RowForcing.Closed 15 s5076 :=
  checked [] seg5076 valid5076

theorem f5077 : RowForcing.Closed 15 s5077 :=
  checked [⟨s5067,f5067⟩,⟨s5076,f5076⟩] seg5077 valid5077

theorem f5078 : RowForcing.Closed 15 s5078 :=
  checked [] seg5078 valid5078

theorem f5079 : RowForcing.Closed 15 s5079 :=
  checked [⟨s5078,f5078⟩] seg5079 valid5079

theorem f5080 : RowForcing.Closed 15 s5080 :=
  checked [⟨s5059,f5059⟩,⟨s5079,f5079⟩] seg5080 valid5080

theorem f5081 : RowForcing.Closed 15 s5081 :=
  checked [⟨s5080,f5080⟩] seg5081 valid5081

theorem f5082 : RowForcing.Closed 15 s5082 :=
  checked [⟨s5075,f5075⟩,⟨s5077,f5077⟩,⟨s5081,f5081⟩] seg5082 valid5082

theorem f5083 : RowForcing.Closed 15 s5083 :=
  checked [⟨s5070,f5070⟩,⟨s5071,f5071⟩,⟨s5082,f5082⟩] seg5083 valid5083

theorem f5084 : RowForcing.Closed 15 s5084 :=
  checked [⟨s5083,f5083⟩] seg5084 valid5084

theorem f5085 : RowForcing.Closed 15 s5085 :=
  checked [⟨s3877,f3877⟩] seg5085 valid5085

theorem f5086 : RowForcing.Closed 15 s5086 :=
  checked [⟨s3877,f3877⟩,⟨s5085,f5085⟩] seg5086 valid5086

theorem f5087 : RowForcing.Closed 15 s5087 :=
  checked [⟨s5084,f5084⟩,⟨s3877,f3877⟩,⟨s5086,f5086⟩] seg5087 valid5087

theorem f5088 : RowForcing.Closed 15 s5088 :=
  checked [] seg5088 valid5088

theorem f5089 : RowForcing.Closed 15 s5089 :=
  checked [⟨s5088,f5088⟩] seg5089 valid5089

theorem f5090 : RowForcing.Closed 15 s5090 :=
  checked [⟨s5089,f5089⟩] seg5090 valid5090

theorem f5091 : RowForcing.Closed 15 s5091 :=
  checked [⟨s5090,f5090⟩] seg5091 valid5091

theorem f5092 : RowForcing.Closed 15 s5092 :=
  checked [⟨s5091,f5091⟩] seg5092 valid5092

theorem f5093 : RowForcing.Closed 15 s5093 :=
  checked [] seg5093 valid5093

theorem f5094 : RowForcing.Closed 15 s5094 :=
  checked [⟨s5093,f5093⟩] seg5094 valid5094

theorem f5095 : RowForcing.Closed 15 s5095 :=
  checked [⟨s5094,f5094⟩] seg5095 valid5095

theorem f5096 : RowForcing.Closed 15 s5096 :=
  checked [⟨s5095,f5095⟩] seg5096 valid5096

theorem f5097 : RowForcing.Closed 15 s5097 :=
  checked [⟨s5087,f5087⟩] seg5097 valid5097

theorem f5098 : RowForcing.Closed 15 s5098 :=
  checked [⟨s5068,f5068⟩,⟨s5087,f5087⟩,⟨s3877,f3877⟩,⟨s5097,f5097⟩] seg5098 valid5098

theorem f5099 : RowForcing.Closed 15 s5099 :=
  checked [⟨s5098,f5098⟩] seg5099 valid5099

theorem f5100 : RowForcing.Closed 15 s5100 :=
  checked [⟨s5092,f5092⟩,⟨s5096,f5096⟩,⟨s5099,f5099⟩] seg5100 valid5100

theorem f5101 : RowForcing.Closed 15 s5101 :=
  checked [⟨s5067,f5067⟩,⟨s5059,f5059⟩,⟨s5068,f5068⟩,⟨s5084,f5084⟩,⟨s5087,f5087⟩,⟨s5100,f5100⟩] seg5101 valid5101

theorem f5102 : RowForcing.Closed 15 s5102 :=
  checked [⟨s5036,f5036⟩,⟨s5059,f5059⟩,⟨s5065,f5065⟩,⟨s5101,f5101⟩] seg5102 valid5102

theorem f5103 : RowForcing.Closed 15 s5103 :=
  checked [] seg5103 valid5103

theorem f5104 : RowForcing.Closed 15 s5104 :=
  checked [⟨s5103,f5103⟩] seg5104 valid5104

theorem f5105 : RowForcing.Closed 15 s5105 :=
  checked [⟨s5104,f5104⟩] seg5105 valid5105

theorem f5106 : RowForcing.Closed 15 s5106 :=
  checked [⟨s5105,f5105⟩] seg5106 valid5106

theorem f5107 : RowForcing.Closed 15 s5107 :=
  checked [] seg5107 valid5107

theorem f5108 : RowForcing.Closed 15 s5108 :=
  checked [] seg5108 valid5108

theorem f5109 : RowForcing.Closed 15 s5109 :=
  checked [] seg5109 valid5109

theorem f5110 : RowForcing.Closed 15 s5110 :=
  checked [] seg5110 valid5110

theorem f5111 : RowForcing.Closed 15 s5111 :=
  checked [⟨s5110,f5110⟩] seg5111 valid5111

theorem f5112 : RowForcing.Closed 15 s5112 :=
  checked [⟨s5108,f5108⟩,⟨s5109,f5109⟩,⟨s5111,f5111⟩] seg5112 valid5112

theorem f5113 : RowForcing.Closed 15 s5113 :=
  checked [⟨s5107,f5107⟩,⟨s5112,f5112⟩] seg5113 valid5113

theorem f5114 : RowForcing.Closed 15 s5114 :=
  checked [⟨s4513,f4513⟩] seg5114 valid5114

theorem f5115 : RowForcing.Closed 15 s5115 :=
  checked [] seg5115 valid5115

theorem f5116 : RowForcing.Closed 15 s5116 :=
  checked [] seg5116 valid5116

theorem f5117 : RowForcing.Closed 15 s5117 :=
  checked [⟨s5116,f5116⟩] seg5117 valid5117

theorem f5118 : RowForcing.Closed 15 s5118 :=
  checked [⟨s5117,f5117⟩] seg5118 valid5118

theorem f5119 : RowForcing.Closed 15 s5119 :=
  checked [] seg5119 valid5119

theorem f5120 : RowForcing.Closed 15 s5120 :=
  checked [⟨s5119,f5119⟩] seg5120 valid5120

theorem f5121 : RowForcing.Closed 15 s5121 :=
  checked [⟨s5115,f5115⟩,⟨s5118,f5118⟩,⟨s5120,f5120⟩] seg5121 valid5121

theorem f5122 : RowForcing.Closed 15 s5122 :=
  checked [⟨s5114,f5114⟩,⟨s5121,f5121⟩] seg5122 valid5122

theorem f5123 : RowForcing.Closed 15 s5123 :=
  checked [⟨s5113,f5113⟩,⟨s5122,f5122⟩] seg5123 valid5123

theorem f5124 : RowForcing.Closed 15 s5124 :=
  checked [] seg5124 valid5124

theorem f5125 : RowForcing.Closed 15 s5125 :=
  checked [⟨s5124,f5124⟩] seg5125 valid5125

theorem f5126 : RowForcing.Closed 15 s5126 :=
  checked [⟨s5125,f5125⟩] seg5126 valid5126

theorem f5127 : RowForcing.Closed 15 s5127 :=
  checked [⟨s5126,f5126⟩] seg5127 valid5127

theorem f5128 : RowForcing.Closed 15 s5128 :=
  checked [⟨s5127,f5127⟩] seg5128 valid5128

theorem f5129 : RowForcing.Closed 15 s5129 :=
  checked [] seg5129 valid5129

theorem f5130 : RowForcing.Closed 15 s5130 :=
  checked [⟨s5129,f5129⟩] seg5130 valid5130

theorem f5131 : RowForcing.Closed 15 s5131 :=
  checked [⟨s3714,f3714⟩,⟨s5128,f5128⟩,⟨s5130,f5130⟩] seg5131 valid5131

theorem f5132 : RowForcing.Closed 15 s5132 :=
  checked [⟨s5102,f5102⟩] seg5132 valid5132

theorem f5133 : RowForcing.Closed 15 s5133 :=
  checked [] seg5133 valid5133

theorem f5134 : RowForcing.Closed 15 s5134 :=
  checked [⟨s5133,f5133⟩] seg5134 valid5134

theorem f5135 : RowForcing.Closed 15 s5135 :=
  checked [⟨s5134,f5134⟩] seg5135 valid5135

theorem f5136 : RowForcing.Closed 15 s5136 :=
  checked [] seg5136 valid5136

theorem f5137 : RowForcing.Closed 15 s5137 :=
  checked [⟨s5136,f5136⟩] seg5137 valid5137

theorem f5138 : RowForcing.Closed 15 s5138 :=
  checked [⟨s5135,f5135⟩,⟨s5137,f5137⟩] seg5138 valid5138

theorem f5139 : RowForcing.Closed 15 s5139 :=
  checked [⟨s5138,f5138⟩] seg5139 valid5139

theorem f5140 : RowForcing.Closed 15 s5140 :=
  checked [] seg5140 valid5140

theorem f5141 : RowForcing.Closed 15 s5141 :=
  checked [⟨s5140,f5140⟩] seg5141 valid5141

theorem f5142 : RowForcing.Closed 15 s5142 :=
  checked [] seg5142 valid5142

theorem f5143 : RowForcing.Closed 15 s5143 :=
  checked [⟨s5141,f5141⟩,⟨s5142,f5142⟩] seg5143 valid5143

theorem f5144 : RowForcing.Closed 15 s5144 :=
  checked [⟨s5143,f5143⟩] seg5144 valid5144

theorem f5145 : RowForcing.Closed 15 s5145 :=
  checked [] seg5145 valid5145

theorem f5146 : RowForcing.Closed 15 s5146 :=
  checked [] seg5146 valid5146

theorem f5147 : RowForcing.Closed 15 s5147 :=
  checked [⟨s5146,f5146⟩] seg5147 valid5147

theorem f5148 : RowForcing.Closed 15 s5148 :=
  checked [⟨s5147,f5147⟩] seg5148 valid5148

theorem f5149 : RowForcing.Closed 15 s5149 :=
  checked [] seg5149 valid5149

theorem f5150 : RowForcing.Closed 15 s5150 :=
  checked [⟨s5149,f5149⟩] seg5150 valid5150

theorem f5151 : RowForcing.Closed 15 s5151 :=
  checked [⟨s5145,f5145⟩,⟨s5148,f5148⟩,⟨s5150,f5150⟩] seg5151 valid5151

theorem f5152 : RowForcing.Closed 15 s5152 :=
  checked [⟨s5144,f5144⟩,⟨s5151,f5151⟩] seg5152 valid5152

theorem f5153 : RowForcing.Closed 15 s5153 :=
  checked [] seg5153 valid5153

theorem f5154 : RowForcing.Closed 15 s5154 :=
  checked [⟨s5153,f5153⟩] seg5154 valid5154

theorem f5155 : RowForcing.Closed 15 s5155 :=
  checked [] seg5155 valid5155

theorem f5156 : RowForcing.Closed 15 s5156 :=
  checked [⟨s5154,f5154⟩,⟨s5155,f5155⟩] seg5156 valid5156

theorem f5157 : RowForcing.Closed 15 s5157 :=
  checked [⟨s5156,f5156⟩] seg5157 valid5157

theorem f5158 : RowForcing.Closed 15 s5158 :=
  checked [] seg5158 valid5158

theorem f5159 : RowForcing.Closed 15 s5159 :=
  checked [⟨s5158,f5158⟩] seg5159 valid5159

theorem f5160 : RowForcing.Closed 15 s5160 :=
  checked [⟨s5159,f5159⟩] seg5160 valid5160

theorem f5161 : RowForcing.Closed 15 s5161 :=
  checked [] seg5161 valid5161

theorem f5162 : RowForcing.Closed 15 s5162 :=
  checked [⟨s5161,f5161⟩] seg5162 valid5162

theorem f5163 : RowForcing.Closed 15 s5163 :=
  checked [⟨s5157,f5157⟩,⟨s5162,f5162⟩] seg5163 valid5163

theorem f5164 : RowForcing.Closed 15 s5164 :=
  checked [] seg5164 valid5164

theorem f5165 : RowForcing.Closed 15 s5165 :=
  checked [⟨s5164,f5164⟩] seg5165 valid5165

theorem f5166 : RowForcing.Closed 15 s5166 :=
  checked [⟨s5165,f5165⟩] seg5166 valid5166

theorem f5167 : RowForcing.Closed 15 s5167 :=
  checked [] seg5167 valid5167

theorem f5168 : RowForcing.Closed 15 s5168 :=
  checked [⟨s5167,f5167⟩] seg5168 valid5168

theorem f5169 : RowForcing.Closed 15 s5169 :=
  checked [⟨s5168,f5168⟩] seg5169 valid5169

theorem f5170 : RowForcing.Closed 15 s5170 :=
  checked [⟨s5169,f5169⟩] seg5170 valid5170

theorem f5171 : RowForcing.Closed 15 s5171 :=
  checked [] seg5171 valid5171

theorem f5172 : RowForcing.Closed 15 s5172 :=
  checked [⟨s5171,f5171⟩] seg5172 valid5172

theorem f5173 : RowForcing.Closed 15 s5173 :=
  checked [⟨s5170,f5170⟩,⟨s5172,f5172⟩] seg5173 valid5173

theorem f5174 : RowForcing.Closed 15 s5174 :=
  checked [⟨s5170,f5170⟩,⟨s5173,f5173⟩] seg5174 valid5174

theorem f5175 : RowForcing.Closed 15 s5175 :=
  checked [⟨s5174,f5174⟩] seg5175 valid5175

theorem f5176 : RowForcing.Closed 15 s5176 :=
  checked [⟨s5175,f5175⟩] seg5176 valid5176

theorem f5177 : RowForcing.Closed 15 s5177 :=
  checked [] seg5177 valid5177

theorem f5178 : RowForcing.Closed 15 s5178 :=
  checked [⟨s5177,f5177⟩] seg5178 valid5178

theorem f5179 : RowForcing.Closed 15 s5179 :=
  checked [⟨s5178,f5178⟩] seg5179 valid5179

theorem f5180 : RowForcing.Closed 15 s5180 :=
  checked [⟨s5179,f5179⟩] seg5180 valid5180

theorem f5181 : RowForcing.Closed 15 s5181 :=
  checked [] seg5181 valid5181

theorem f5182 : RowForcing.Closed 15 s5182 :=
  checked [⟨s5181,f5181⟩] seg5182 valid5182

theorem f5183 : RowForcing.Closed 15 s5183 :=
  checked [⟨s5180,f5180⟩,⟨s5182,f5182⟩] seg5183 valid5183

theorem f5184 : RowForcing.Closed 15 s5184 :=
  checked [⟨s5180,f5180⟩,⟨s5183,f5183⟩] seg5184 valid5184

theorem f5185 : RowForcing.Closed 15 s5185 :=
  checked [⟨s5166,f5166⟩,⟨s5176,f5176⟩,⟨s5180,f5180⟩,⟨s5184,f5184⟩] seg5185 valid5185

theorem f5186 : RowForcing.Closed 15 s5186 :=
  checked [⟨s5166,f5166⟩,⟨s5176,f5176⟩,⟨s5185,f5185⟩] seg5186 valid5186

theorem f5187 : RowForcing.Closed 15 s5187 :=
  checked [⟨s5160,f5160⟩,⟨s5163,f5163⟩,⟨s5186,f5186⟩] seg5187 valid5187

theorem f5188 : RowForcing.Closed 15 s5188 :=
  checked [] seg5188 valid5188

end ErdosGyarfas.Rows.K15
